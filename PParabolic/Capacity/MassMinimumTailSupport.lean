/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.TorsionSupersolutions
public import PParabolic.Dirichlet.Comparison.OpenSetComparison
public import PParabolic.Supersolutions.Majorants
public import PParabolic.Supersolutions.Properties
public import PParabolic.Equation.Weak.ContinuousSubsolutionMaximum
public import PParabolic.Supersolutions.ConstantFutureExtension
public import PParabolic.Supersolutions.Capacity.WeakToSuperparabolic
public import PParabolic.Equation.Weak.CarrierAdapters
public import PParabolic.Obstacle.Capacity.SuperToWeak
public import PParabolic.Analysis.EssentialLowerLimit
public import PParabolic.Capacity.MassMinimumLocalStep
public import PParabolic.Capacity.DecreasingCompactCutoffs
namespace Wiener
end Wiener
namespace Wiener.Capacity
end Wiener.Capacity

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open LocalEnergy.Weak Wiener.Comparison
open scoped Topology ENNReal ContDiff

namespace Wiener.Capacity

private theorem superparabolic_congr_on_tail {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {v w : PParabolic.Space n × ℝ → EReal}
    (hv : PParabolic.IsSuperparabolic p U v) (he : EqOn v w U) : PParabolic.IsSuperparabolic p U w := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    apply LowerSemicontinuousWithinAt.congr_of_eventuallyEq (hv.1 z hz) hz
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact he hy
  · intro z hz
    rw [← he hz]
    exact hv.2.1 z hz
  · apply hv.2.2.1.trans
    apply closure_mono
    rintro z ⟨hz, hfinite⟩
    exact ⟨hz, (he hz ▸ hfinite)⟩
  · intro a b s t hab hst hcl h hc hp hbd z hz
    rw [← he (hcl (subset_closure hz))]
    apply hv.2.2.2 a b s t hab hst hcl h hc hp _ z hz
    intro y hy
    rw [he (hcl (PParabolic.Supersolutions.Internal.Comparison.comparisonBoundary_subset_closure_box a b s t hst hy))]
    exact hbd y hy

/-- Torsion comparison for the actual bounded continuous homogeneous source
on each finite tail cylinder.  No zero lateral energy trace is assumed. -/
private theorem mass_minimum_continuous_homogeneous_tail_decay {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R c : ℝ) (hR : 0 < R) (u : PParabolic.Space n × ℝ → ℝ)
    (hbound : ∃ H : ℝ, ∀ z ∈ PParabolic.euclideanBall R ×ˢ Ioi c,
      0 ≤ u z ∧ u z ≤ H)
    (hcont : ∀ T : ℝ, c < T →
      ContinuousOn u (closure (PParabolic.euclideanBall R) ×ˢ Icc c T))
    (hlateral : ∀ T : ℝ, c < T → ∀ x ∈ frontier (PParabolic.euclideanBall R),
      ∀ t ∈ Icc c T, u (x,t) = 0)
    (hhom : ∀ T : ℝ, c < T →
      PParabolic.IsWeakSolution p (PParabolic.euclideanBall R ×ˢ Ioo c T) u) :
    Tendsto (fun t : ℝ => sSup ((fun x : PParabolic.Space n => u (x,t)) '' PParabolic.euclideanBall R))
      atTop (𝓝 0) := by
  classical
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall R
  let H : ℝ := Classical.choose hbound
  have hH : ∀ z ∈ PParabolic.euclideanBall R ×ˢ Ioi c, 0 ≤ u z ∧ u z ≤ H :=
    Classical.choose_spec hbound
  let a : ℝ := max H 0 + 1
  let R₁ : ℝ := 2 * R
  let M : ℝ := R₁ ^ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p
  let m : ℝ := M - R ^ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p
  let k : ℝ := PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p
  have hR₁ : 0 < R₁ := by dsimp [R₁]; linarith
  have hRR₁ : R < R₁ := by dsimp [R₁]; linarith
  have hA : 0 < a := by dsimp [a]; positivity
  have hAn : 0 ≤ a := hA.le
  have hpCases : p.val < 2 ∨ 2 < p.val := by
    rcases hp with ⟨_, hp2⟩ | hp2
    · exact Or.inl hp2
    · exact Or.inr hp2
  let Bsmall : ℝ → ℝ := fun t =>
      (max ((a/m) ^ (2-p.val) - (2-p.val) * k * (t-c) / M) 0) ^
        (1 / (2-p.val))
  let B : ℝ → ℝ := if h : p.val < 2 then Bsmall
    else PParabolic.Regularity.Internal.LocalEnergy.degenerateTorsionAmplitude p M k (a/m) c
  have hBbranch :
      ((a = 0 ∧ B = 0) ∨
       (2 < p.val ∧ 0 < a ∧
         B = PParabolic.Regularity.Internal.LocalEnergy.degenerateTorsionAmplitude p M k (a/m) c) ∨
       (p.val < 2 ∧ B = Bsmall)) := by
    by_cases hs : p.val < 2
    · right
      right
      refine ⟨hs, ?_⟩
      funext t
      simp [B, Bsmall, hs]
    · rcases hpCases with hpLow | hpHigh
      · exact False.elim (hs hpLow)
      · right
        left
        exact ⟨hpHigh, hA, by simp [B, hs]⟩
  have hn1 : 1 ≤ n := by omega
  have hcalc := PParabolic.Regularity.Internal.LocalEnergy.torsion_ode_supersolutions_continuous
    hn1 p R R₁ a c (by linarith [hR]) hRR₁ hAn hpCases
  have hprofile := hcalc.1
  have hprofileEq : ∀ x ∈ D, 0 < m ∧
      m ≤ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁ x ∧
      PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁ x ≤ M := by
    simpa only [D, M, m, PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower] using hprofile
  have hresult := hcalc.2.2 B hBbranch
  have hprefix := hresult.1
  have htail := hresult.2
  have _hBsourceJointContinuous := htail.2
  have hBcontinuous := htail.1
  have hBc := hprefix.1
  have hrest1 := hprefix.2
  have hBnonneg := hrest1.1
  have hrest2 := hrest1.2
  have hBanti := hrest2.1
  have hrest3 := hrest2.2
  have hBlim := hrest3.1
  have hrest4 := hrest3.2
  have hBzero := hrest4.1
  have hrest5 := hrest4.2
  have hBderiv := hrest5.1
  have hrest6 := hrest5.2
  have hBlocal := hrest6.1
  have hBformula := hrest6.2
  let V : PParabolic.Space n × ℝ → ℝ := fun z => B z.2 * PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁ z.1
  have hprofileCont : Continuous (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile (n := n) p R₁) :=
    (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile_contDiff_one p R₁).continuous
  have hVcont (T : ℝ) (hT : c < T) :
      ContinuousOn V (closure D ×ˢ Icc c T) := by
    dsimp [V]
    exact (hBcontinuous.comp continuous_snd.continuousOn
      (mapsTo_snd_prod.mono_right Icc_subset_Ici_self)).mul
        ((hprofileCont.comp continuous_fst).continuousOn)
  have hprofileClosure : ∀ x ∈ closure D,
      m ≤ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁ x ∧
      PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁ x ≤ M := by
    intro x hx
    have hclosed : IsClosed
        ((fun y : PParabolic.Space n => PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁ y) ⁻¹' Icc m M) :=
      isClosed_Icc.preimage hprofileCont
    have hDsub : D ⊆
        (fun y : PParabolic.Space n => PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁ y) ⁻¹' Icc m M := by
      intro y hy
      exact ⟨(hprofileEq y hy).2.1, (hprofileEq y hy).2.2⟩
    have hx' := closure_minimal hDsub hclosed hx
    exact hx'
  have hVclosedBound (T : ℝ) (hT : c < T) (z : PParabolic.Space n × ℝ)
      (hz : z ∈ closure D ×ˢ Icc c T) : 0 ≤ V z ∧ V z ≤ M * B z.2 := by
    have hBz := hBnonneg z.2 hz.2.1
    have hF := hprofileClosure z.1 hz.1
    have hmpos : 0 < m := by
      have h0D : (0 : PParabolic.Space n) ∈ D := by
        simp [D, PParabolic.euclideanBall, PParabolic.Analysis.spatialLength_eq_norm, hR]
      exact (hprofileEq 0 h0D).1
    constructor
    · exact mul_nonneg hBz (le_trans hmpos.le hF.1)
    · calc
        V z ≤ B z.2 * M := by
          dsimp [V]
          exact mul_le_mul_of_nonneg_left hF.2 hBz
        _ = M * B z.2 := mul_comm _ _
  have hTorsion :
      ∀ T : ℝ, c < T →
        PParabolic.IsSuperparabolic p (D ×ˢ Ioo c T) (fun z => (V z : EReal)) := by
    intro T hT
    let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder D c T
    have hQ : IsOpen Q := by
      change IsOpen (D ×ˢ Ioo c T)
      exact (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
    let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => B z.2 • PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionGradient p z.1
    obtain ⟨hEnergy, hIneq⟩ := hBlocal T hT
    have hcar := hEnergy.open_carriers
    have hVweak : PParabolic.IsWeakSupersolution p Q V := by
      refine ⟨?_, G, ?_, ?_⟩
      · change PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p
          (PParabolic.spaceTimeCylinder D c T) V
        exact hcar.1
      · change PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.spaceTimeCylinder D c T) V G
        exact hcar.2
      intro φ hφ
      have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D c T =
          (volume : Measure (PParabolic.Space n × ℝ)).restrict Q := by
        rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
        simp [Q, PParabolic.spaceTimeCylinder]
      rw [← hμ]
      simpa [Q, D, V, G, PParabolic.spaceTimeCylinder] using hIneq φ hφ
    have hVlower : ∀ z ∈ Q, ∃ W : Set (PParabolic.Space n × ℝ), W ∈ 𝓝 z ∧
        ∃ q : ℝ, ∀ᵐ y ∂(volume.restrict Q).restrict W, q ≤ V y := by
      intro z hz
      refine ⟨univ, univ_mem, 0, ?_⟩
      have hAE : ∀ᵐ y ∂(volume.restrict Q).restrict univ, y ∈ Q := by
        simpa only [Measure.restrict_univ] using ae_restrict_mem hQ.measurableSet
      filter_upwards [hAE] with y hy
      exact (hVclosedBound T hT y (by exact ⟨subset_closure hy.1, hy.2.1.le, hy.2.2.le⟩)).1
    obtain ⟨vcan, hcan, hcanSuper⟩ :=
      PParabolic.IsWeakSupersolution.isSuperparabolic_essLiminf hn p Q hQ V hVweak hVlower
    have hVequal : EqOn vcan (fun z => (V z : EReal)) Q := by
      intro z hz
      rw [hcan ⟨z, hz⟩]
      apply PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_eq_of_continuousAt Q hQ V ⟨z,hz⟩
      exact (hVcont T hT z (by exact ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩)).continuousAt
        (mem_of_superset (hQ.mem_nhds hz) (by
          intro y hy
          exact ⟨subset_closure hy.1, hy.2.1.le, hy.2.2.le⟩))
    exact superparabolic_congr_on_tail hcanSuper hVequal
  have hUsub : ∀ T : ℝ, c < T →
      PParabolic.IsSubparabolic p (D ×ˢ Ioo c T) (fun z => (u z : EReal)) := by
    intro T hT
    let Q : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo c T
    have hQ : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
    have hnegLower : ∀ z ∈ Q, ∃ W : Set (PParabolic.Space n × ℝ), W ∈ 𝓝 z ∧
        ∃ q : ℝ, ∀ᵐ y ∂(volume.restrict Q).restrict W, q ≤ -u y := by
      intro z hz
      refine ⟨univ, univ_mem, -max H 0, ?_⟩
      have hAE : ∀ᵐ y ∂(volume.restrict Q).restrict univ, y ∈ Q := by
        simpa only [Measure.restrict_univ] using ae_restrict_mem hQ.measurableSet
      filter_upwards [hAE] with y hy
      have hb := hH y ⟨hy.1, hy.2.1⟩
      exact neg_le_neg (hb.2.trans (le_max_left _ _))
    have hnegWeak : PParabolic.IsWeakSupersolution p Q (fun z => -u z) := by
      obtain ⟨G, hG⟩ := PParabolic.Equation.Internal.Comparison.openSolution_neg_exists_raw (hhom T hT)
      exact (PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw p Q hQ (fun z => -u z)).mpr ⟨G,hG⟩
    obtain ⟨vcan, hcan, hvcan⟩ :=
      PParabolic.IsWeakSupersolution.isSuperparabolic_essLiminf hn p Q hQ (fun z => -u z) hnegWeak hnegLower
    have hUcontQ : ContinuousOn (fun z => -u z) Q := by
      apply (hcont T hT).neg.mono
      intro z hz
      exact ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩
    have hEq : EqOn vcan (fun z => -(u z : EReal)) Q := by
      intro z hz
      rw [hcan ⟨z,hz⟩]
      apply PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_eq_of_continuousAt Q hQ (fun y => -u y) ⟨z,hz⟩
      exact (hUcontQ z hz).continuousAt (hQ.mem_nhds hz)
    change PParabolic.IsSuperparabolic p Q (fun z => -(u z : EReal))
    exact superparabolic_congr_on_tail hvcan hEq
  have hQbounded (T : ℝ) : Bornology.IsBounded (D ×ˢ Ioo c T) :=
    (PParabolic.Analysis.isBounded_euclideanBall R).prod (Metric.isBounded_Ioo c T)
  have hcomparison (T : ℝ) (hT : c < T) (δ : ℝ) (hδ : 0 < δ) :
      ∀ z ∈ D ×ˢ Ioo c T, z.2 < T →
        (u z : EReal) ≤ ((V z + δ : ℝ) : EReal) := by
    let Q : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo c T
    have hQ : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
    have hQC : Q ⊆ closure D ×ˢ Icc c T := by
      intro z hz
      exact ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩
    have hUs : UpperSemicontinuousOn (fun z => (u z : EReal))
        (closure D ×ˢ Icc c T) :=
      (continuous_coe_real_ereal.comp_continuousOn (hcont T hT)).upperSemicontinuousOn
    have hWl : LowerSemicontinuousOn (fun z => ((V z + δ : ℝ) : EReal))
        (closure D ×ˢ Icc c T) :=
      (continuous_coe_real_ereal.comp_continuousOn
        ((hVcont T hT).add continuousOn_const)).lowerSemicontinuousOn
    have hUboundClosed (z : PParabolic.Space n × ℝ) (hz : z ∈ closure D ×ˢ Icc c T) :
        0 ≤ u z ∧ u z ≤ a := by
      have hCclosed : IsClosed (closure D ×ˢ Icc c T) :=
        isClosed_closure.prod isClosed_Icc
      have hRange : IsClosed
          ((closure D ×ˢ Icc c T) ∩ (fun y => u y) ⁻¹' Icc (0:ℝ) (max H 0)) := by
        exact ((hcont T hT).preimage_isClosed_of_isClosed hCclosed isClosed_Icc)
      have hQinside : D ×ˢ Ioo c T ⊆
          (closure D ×ˢ Icc c T) ∩ (fun y => u y) ⁻¹' Icc (0:ℝ) (max H 0) := by
        intro y hy
        have hby := hH y ⟨hy.1, hy.2.1⟩
        exact ⟨⟨subset_closure hy.1, hy.2.1.le, hy.2.2.le⟩,
          ⟨hby.1, hby.2.trans (le_max_left _ _)⟩⟩
      have hz' : z ∈ closure (D ×ˢ Ioo c T) := by
        rw [closure_prod_eq, closure_Ioo hT.ne]
        exact hz
      have hmem := closure_minimal hQinside hRange hz'
      have h0 := hmem.2.1
      have hHi := hmem.2.2
      constructor
      · exact h0
      · exact le_trans hHi (by dsimp [a]; exact le_add_of_nonneg_right (by norm_num))
    have hboundary : ∀ ζ ∈ frontier Q, ζ.2 < T →
        ⊥ < Filter.liminf (fun z => ((V z + δ : ℝ) : EReal)) (𝓝[Q] ζ) ∧
        Filter.limsup (fun z => (u z : EReal)) (𝓝[Q] ζ) < ⊤ ∧
        Filter.limsup (fun z => (u z : EReal)) (𝓝[Q] ζ) ≤
          Filter.liminf (fun z => ((V z + δ : ℝ) : EReal)) (𝓝[Q] ζ) := by
      intro ζ hζ hζT
      have hζfront := hζ
      rw [hQ.frontier_eq] at hζfront
      have hζC : ζ ∈ closure D ×ˢ Icc c T := by
        rw [closure_prod_eq, closure_Ioo hT.ne] at hζfront
        exact hζfront.1
      have hζnot : ζ ∉ Q := hζfront.2
      have htime : c ≤ ζ.2 ∧ ζ.2 ≤ T := hζC.2
      have hboundaryOrder : u ζ ≤ V ζ + δ := by
        by_cases htc : ζ.2 = c
        · have hbase : u ζ ≤ V ζ := by
            apply (hUboundClosed ζ hζC).2.trans
            have hF := hprofileClosure ζ.1 hζC.1
            have hmpos : 0 < m := by
              have h0 := hprofileEq 0 (by simp [D, PParabolic.euclideanBall, PParabolic.Analysis.spatialLength_eq_norm, hR])
              exact h0.1
            dsimp [V]
            rw [htc]
            have hBc' : B c = a/m := by simpa [M, m] using hBc
            rw [hBc']
            calc
              a = (a/m) * m := by field_simp [hmpos.ne']
              _ ≤ (a/m) * PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁ ζ.1 :=
                mul_le_mul_of_nonneg_left hF.1 (div_nonneg hA.le hmpos.le)
          linarith
        · have hbase : u ζ ≤ V ζ := by
            have hnotD : ζ.1 ∉ D := by
              intro hx
              apply hζnot
              have hct : c < ζ.2 := lt_of_le_of_ne htime.1 (Ne.symm htc)
              exact ⟨hx, hct, hζT⟩
            have hfrontD : ζ.1 ∈ frontier D := by
              rw [(PParabolic.Analysis.isOpen_euclideanBall R).frontier_eq]
              exact ⟨hζC.1, hnotD⟩
            rw [hlateral T hT ζ.1 hfrontD ζ.2 ⟨htime.1, htime.2⟩]
            exact (hVclosedBound T hT ζ hζC).1
          linarith
      have hUlimsup : Filter.limsup (fun z => (u z : EReal)) (𝓝[Q] ζ) ≤
          (u ζ : EReal) :=
        upperSemicontinuousWithinAt_iff_limsup_le.mp ((hUs ζ hζC).mono hQC)
      have hWliminf : ((V ζ + δ : ℝ) : EReal) ≤
          Filter.liminf (fun z => ((V z + δ : ℝ) : EReal)) (𝓝[Q] ζ) := by
        apply le_of_forall_lt
        intro q hq
        obtain ⟨q0,hqq0,hq0V⟩ := EReal.exists_between_coe_real hq
        have hev : ∀ᶠ y in 𝓝[Q] ζ,
            (q0 : EReal) ≤ ((V y + δ : ℝ) : EReal) := by
          have hevent := lowerSemicontinuousWithinAt_iff.mp ((hWl ζ hζC).mono hQC)
            (q0 : EReal) hq0V
          exact hevent.mono fun y hy => hy.le
        exact hqq0.trans_le (Filter.le_liminf_of_le (by isBoundedDefault) hev)
      have hpositive : (0 : EReal) < ((V ζ + δ : ℝ) : EReal) := by
        apply EReal.coe_lt_coe_iff.mpr
        linarith [(hVclosedBound T hT ζ hζC).1]
      have hfinite : (u ζ : EReal) < ⊤ := EReal.coe_lt_top _
      have hzeroW : ((0 : ℝ) : EReal) ≤ ((V ζ + δ : ℝ) : EReal) :=
        EReal.coe_le_coe_iff.mpr (by linarith [(hVclosedBound T hT ζ hζC).1])
      have hbotlim : (⊥ : EReal) < Filter.liminf
          (fun z => ((V z + δ : ℝ) : EReal)) (𝓝[Q] ζ) :=
        (EReal.bot_lt_coe 0).trans_le (hzeroW.trans hWliminf)
      exact ⟨hbotlim,
        hUlimsup.trans_lt hfinite,
        (hUlimsup.trans (EReal.coe_le_coe_iff.mpr hboundaryOrder)).trans hWliminf⟩
    have hVshift : PParabolic.IsSuperparabolic p Q (fun z => ((V z + δ : ℝ) : EReal)) :=
      PParabolic.Obstacle.Internal.Comparison.real_superparabolic_add_constant_source p Q V (hTorsion T hT) δ
    exact PParabolic.Dirichlet.Internal.Comparison.open_set_superparabolic_comparison_source hn p hp Q hQ (hQbounded T)
      (fun z => ((V z + δ : ℝ) : EReal)) (fun z => (u z : EReal))
      hVshift (hUsub T hT) T hboundary
  have hcenter : (0 : PParabolic.Space n) ∈ D := by
    simp [D, PParabolic.euclideanBall, PParabolic.Analysis.spatialLength_eq_norm, hR]
  have hnonempty (t : ℝ) : ((fun x : PParabolic.Space n => u (x,t)) '' D).Nonempty :=
    ⟨u (0,t), ⟨0,hcenter,rfl⟩⟩
  have hlow : ∀ᶠ t : ℝ in atTop,
      0 ≤ sSup ((fun x : PParabolic.Space n => u (x,t)) '' D) := by
    filter_upwards [eventually_gt_atTop c] with t hct
    have hBdd : BddAbove ((fun x : PParabolic.Space n => u (x,t)) '' D) :=
      ⟨max H 0, by rintro y ⟨x,hx,rfl⟩; exact (hH (x,t) ⟨hx, by simpa using hct⟩).2.trans (le_max_left _ _)⟩
    exact (hH (0,t) ⟨hcenter, by simpa using hct⟩).1.trans
      (le_csSup hBdd ⟨0,hcenter,rfl⟩)
  have hupper (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ t : ℝ in atTop,
      sSup ((fun x : PParabolic.Space n => u (x,t)) '' D) ≤ δ + M * B t := by
    filter_upwards [eventually_gt_atTop c] with t hct
    let T := t + 1
    have hT : c < T := by dsimp [T]; linarith
    apply csSup_le (hnonempty t)
    rintro y ⟨x,hx,rfl⟩
    have hcmp := hcomparison T hT δ hδ (x,t) ⟨hx, by dsimp [T]; constructor <;> linarith⟩
      (by dsimp [T]; linarith)
    have hF := hprofileEq x hx
    have hBt := hBnonneg t (by linarith)
    have hle : V (x,t) + δ ≤ δ + M * B t := by
      dsimp [V]
      calc
        B t * PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁ x + δ =
          δ + B t * PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁ x := by ring
        _ ≤ δ + B t * M := by
          linarith [mul_le_mul_of_nonneg_left hF.2.2 hBt]
        _ = δ + M * B t := by ring
    exact EReal.coe_le_coe_iff.mp (hcmp.trans (EReal.coe_le_coe_iff.mpr hle))
  have hterm : Tendsto (fun t : ℝ => M * B t) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hBlim
  apply tendsto_order.2
  constructor
  · intro b hb
    filter_upwards [hlow] with t ht
    exact lt_of_lt_of_le hb ht
  · intro b hb
    let δ := b / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hδlim : Tendsto (fun _ : ℝ => δ) atTop (𝓝 δ) := tendsto_const_nhds
    have htermδ : Tendsto (fun t : ℝ => δ + M * B t) atTop (𝓝 δ) :=
      by simpa only [add_zero] using hδlim.add hterm
    have hδb : δ < b := by dsimp [δ]; linarith
    have htermB := (tendsto_order.mp htermδ).2 b hδb
    filter_upwards [hupper δ hδ, htermB] with t hu ht
    exact lt_of_le_of_lt hu ht

end Wiener.Capacity


namespace Wiener.Capacity

/-- A positive superlevel of a bounded continuous zero-boundary homogeneous
 tail is compactly contained in the continuation cylinder. The upper time
 exclusion uses the actual homogeneous tail theorem. -/
theorem _root_.PParabolic.Capacity.Internal.Capacity.mass_minimum_positive_superlevel_compact_source {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b c : ℝ) (hR : 0 < R) (hbc : b < c)
    (U : PParabolic.Space n × ℝ → ℝ)
    (hbound : ∃ H : ℝ, ∀ z ∈ PParabolic.euclideanBall R ×ˢ Ioi c,
      0 ≤ U z ∧ U z ≤ H)
    (hcont : ∀ T : ℝ, b < T →
      ContinuousOn U (closure (PParabolic.euclideanBall R) ×ˢ Icc b T))
    (hbottom : ∀ x ∈ closure (PParabolic.euclideanBall R), U (x,b) = 0)
    (hlateral : ∀ T : ℝ, b < T → ∀ x ∈ frontier (PParabolic.euclideanBall R),
      ∀ t ∈ Icc b T, U (x,t) = 0)
    (hhom : ∀ T : ℝ, c < T →
      PParabolic.IsWeakSolution p (PParabolic.euclideanBall R ×ˢ Ioo c T) U)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ T : ℝ, 0 < δ ∧ b + δ < T ∧
      (∀ x ∈ closure (PParabolic.euclideanBall R), ∀ t ∈ Icc b (b+δ), U (x,t) < ε) ∧
      (∀ x ∈ PParabolic.euclideanBall R, ∀ t, T ≤ t → U (x,t) < ε) ∧
      IsCompact ((PParabolic.euclideanBall R ×ˢ Ioi b) ∩ {z | ε ≤ U z}) ∧
      ((PParabolic.euclideanBall R ×ˢ Ioi b) ∩ {z | ε ≤ U z}) ⊆
        closure (PParabolic.euclideanBall R) ×ˢ Icc (b+δ) T := by
  classical
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall R
  let Ω : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioi b
  have hDbdd : Bornology.IsBounded D := PParabolic.Analysis.isBounded_euclideanBall R
  have hDcompact : IsCompact (closure D) := hDbdd.isCompact_closure
  let Tearly : ℝ := c+1
  have hbTearly : b < Tearly := by dsimp [Tearly]; linarith
  let Kearly : Set (PParabolic.Space n × ℝ) := closure D ×ˢ Icc b Tearly
  have hKearly : IsCompact Kearly := hDcompact.prod isCompact_Icc
  obtain ⟨δ₀,hδ₀,huniform⟩ := Metric.uniformContinuousOn_iff.mp
    (hKearly.uniformContinuousOn_of_continuous (hcont Tearly hbTearly)) ε hε
  let δ : ℝ := min (δ₀/2) ((Tearly-b)/2)
  have hδ : 0 < δ := lt_min (by linarith) (by dsimp [Tearly]; linarith)
  have hδδ₀ : δ < δ₀ := by
    dsimp [δ]
    exact (min_le_left _ _).trans_lt (by linarith)
  have hδearly : b+δ < Tearly := by
    dsimp [δ]
    have hmin := min_le_right (δ₀/2) ((Tearly-b)/2)
    linarith
  have hearly : ∀ x ∈ closure D, ∀ t ∈ Icc b (b+δ), U (x,t) < ε := by
    intro x hx t ht
    have htEarly : t ∈ Icc b Tearly := ⟨ht.1, ht.2.trans hδearly.le⟩
    have hxEarly : (x,t) ∈ Kearly := ⟨hx,htEarly⟩
    have hbEarly : (x,b) ∈ Kearly := ⟨hx,⟨le_rfl,hbTearly.le⟩⟩
    have hdist : dist (x,t) (x,b) < δ₀ := by
      have hdistEq : dist (x,t) (x,b) = t-b := by
        have hprod : dist (x,t) (x,b) = dist t b := by simp
        rw [hprod]
        simp [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      rw [hdistEq]
      have htδ : t-b ≤ δ := by linarith [ht.2]
      exact htδ.trans_lt hδδ₀
    have hclose := huniform (x,t) hxEarly (x,b) hbEarly hdist
    have habs : |U (x,t)-U (x,b)| < ε := by
      simpa [Real.dist_eq] using hclose
    have habs' := abs_lt.mp habs
    rw [hbottom x hx] at habs'
    linarith [habs'.2]
  have hdecay := Wiener.Capacity.mass_minimum_continuous_homogeneous_tail_decay
    hn p hp R c hR U hbound
    (fun T hT => (hcont T (lt_trans hbc hT)).mono (by
      intro z hz
      exact ⟨hz.1,⟨hbc.le.trans hz.2.1,hz.2.2⟩⟩))
    (fun T hT x hx t ht => hlateral T (lt_trans hbc hT) x hx t
      ⟨hbc.le.trans ht.1,ht.2⟩)
    hhom
  have heventually := hdecay.eventually (Iio_mem_nhds hε)
  obtain ⟨T₀,hT₀⟩ := Filter.eventually_atTop.mp heventually
  let T : ℝ := max Tearly (max T₀ (b+δ))
  have hTearly : Tearly ≤ T := le_max_left _ _
  have hT0 : T₀ ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hbδT : b+δ ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  have hcT : c < T := lt_of_lt_of_le (by dsimp [Tearly]; linarith) hTearly
  have htail : ∀ x ∈ D, ∀ t, T ≤ t → U (x,t) < ε := by
    obtain ⟨H,hH⟩ := hbound
    intro x hx t ht
    have hct : c < t := lt_of_lt_of_le hcT ht
    have hBdd : BddAbove ((fun y : PParabolic.Space n => U (y,t)) '' D) := by
      refine ⟨H,?_⟩
      rintro y ⟨y',hy',rfl⟩
      exact (hH (y',t) ⟨hy',by simpa using hct⟩).2
    have hUsup : U (x,t) ≤ sSup ((fun y : PParabolic.Space n => U (y,t)) '' D) :=
      le_csSup hBdd ⟨x,hx,rfl⟩
    have hsmall := hT₀ t (le_trans hT0 ht)
    exact hUsup.trans_lt (Set.mem_Iio.mp hsmall)
  let K₀ : Set (PParabolic.Space n × ℝ) := closure D ×ˢ Icc (b+δ) T
  have hK₀ : IsCompact K₀ := hDcompact.prod isCompact_Icc
  have hK₀sub : K₀ ⊆ closure D ×ˢ Icc b T := by
    intro z hz
    exact ⟨hz.1,⟨le_trans (le_add_of_nonneg_right hδ.le) hz.2.1,hz.2.2⟩⟩
  have hclosed : IsClosed (K₀ ∩ U ⁻¹' Ici ε) :=
    ((hcont T (lt_trans hbc hcT)).mono hK₀sub).preimage_isClosed_of_isClosed
      hK₀.isClosed isClosed_Ici
  have hK₀level : IsCompact (K₀ ∩ U ⁻¹' Ici ε) :=
    hK₀.of_isClosed_subset hclosed inter_subset_left
  have hK₀levelΩ : K₀ ∩ U ⁻¹' Ici ε ⊆ Ω := by
    rintro z ⟨hzK,hzlevel⟩
    have hxD : z.1 ∈ D := by
      by_contra hxnot
      have hxfront : z.1 ∈ frontier D := by
        rw [(PParabolic.Analysis.isOpen_euclideanBall R).frontier_eq]
        exact ⟨hzK.1,hxnot⟩
      have hzero := hlateral T (lt_trans hbc hcT) z.1 hxfront z.2
        ⟨(le_add_of_nonneg_right hδ.le).trans hzK.2.1,hzK.2.2⟩
      change ε ≤ U (z.1,z.2) at hzlevel
      linarith [hzlevel]
    have hbz : b < z.2 :=
      lt_of_lt_of_le (lt_add_of_pos_right b hδ) hzK.2.1
    exact ⟨hxD,hbz⟩
  have hΩlevelK₀ : Ω ∩ U ⁻¹' Ici ε ⊆ K₀ := by
    rintro z ⟨hzΩ,hzlevel⟩
    refine ⟨subset_closure hzΩ.1,?_,?_⟩
    · by_contra hnot
      have hlt : z.2 < b+δ := lt_of_not_ge hnot
      have htime : z.2 ∈ Icc b (b+δ) := ⟨(Set.mem_Ioi.mp hzΩ.2).le,hlt.le⟩
      have hsmall := hearly z.1 (subset_closure hzΩ.1) z.2 htime
      change ε ≤ U (z.1,z.2) at hzlevel
      linarith [hzlevel]
    · by_contra hnot
      have hlt : T < z.2 := lt_of_not_ge hnot
      have htime : T ≤ z.2 := hlt.le
      have hsmall := htail z.1 hzΩ.1 z.2 htime
      change ε ≤ U (z.1,z.2) at hzlevel
      linarith [hzlevel]
  have hEeq : Ω ∩ U ⁻¹' Ici ε = K₀ ∩ U ⁻¹' Ici ε := by
    apply Subset.antisymm
    · intro z hz
      exact ⟨hΩlevelK₀ hz,hz.2⟩
    · intro z hz
      exact ⟨hK₀levelΩ hz,hz.2⟩
  refine ⟨δ,T,hδ,lt_of_lt_of_le hδearly hTearly,hearly,htail,?_,?_⟩
  · change IsCompact (Ω ∩ U ⁻¹' Ici ε)
    rw [hEeq]
    exact hK₀level
  · change Ω ∩ U ⁻¹' Ici ε ⊆ closure D ×ˢ Icc (b+δ) T
    rw [hEeq]
    exact inter_subset_left

end Wiener.Capacity
