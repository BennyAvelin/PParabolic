/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialRecursiveCutoffs
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal ContDiff

/-- The same recursively selected canonical cutoff potentials realize the
source neighborhood, shifted majorant, raw reduction, and source limits. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.compactPotential_recursive_majorant_and_limit {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) :
    ∃ (h : ℕ → PParabolic.Space n × ℝ → ℝ) (S : Set (PParabolic.Space n × ℝ))
      (U : ℕ → PParabolic.Space n × ℝ → ℝ) (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      IsCompact S ∧ S ⊆ PParabolic.Capacity.continuation d ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (h j) ∧ HasCompactSupport (h j) ∧
        tsupport (h j) ⊆ S ∧ d.compactSet ⊆ interior {z | h j z = 1} ∧
        ∀ z, 0 ≤ h j z ∧ h j z ≤ 1) ∧
      (∀ z, Antitone (fun j => h j z)) ∧
      (∀ j, tsupport (h (j+1)) ⊆ interior {z | h j z = 1} ∧
        tsupport (h (j+1)) ⊆ PParabolic.Capacity.continuation d ∩
          Metric.thickening (1 / ((j : ℝ) + 2)) d.compactSet) ∧
      (∀ O : Set (PParabolic.Space n × ℝ), IsOpen O → d.compactSet ⊆ O →
        ∀ᶠ j in atTop, tsupport (h j) ⊆ O) ∧
      (∀ j, ContinuousOn (U j) (closure (PParabolic.euclideanBall d.radius) ×ˢ Ici d.bottom) ∧
        ∀ z ∈ PParabolic.Capacity.continuation d, 0 ≤ U j z ∧ U j z ≤ d.height ∧
          d.height * h j z ≤ U j z) ∧
      (∀ j z, z ∈ PParabolic.Capacity.continuation d →
        PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Capacity.continuation d)
          (fun y => d.height * h j y) z = (U j z : EReal)) ∧
      (∀ j, PParabolic.IsWeakSupersolutionWith p
        (PParabolic.Capacity.continuation d) (U j) (G j)) ∧
      (∀ j z, z ∈ PParabolic.Capacity.continuation d → U (j+1) z ≤ U j z) ∧
      (∀ v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p (PParabolic.Capacity.continuation d) (PParabolic.Capacity.obstacle d),
        ∀ ε : ℝ, 0 < ε → ∃ O : Set (PParabolic.Space n × ℝ), IsOpen O ∧
          d.compactSet ⊆ O ∧ O ⊆ PParabolic.Capacity.continuation d ∧
          (∀ z ∈ O, (d.height - ε : EReal) < v z) ∧
          ∀ᶠ j in atTop, tsupport (h j) ⊆ O ∧
            (fun z => v z + (ε : EReal)) ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p
              (PParabolic.Capacity.continuation d) (fun z => d.height * h j z) ∧
            ∀ z ∈ PParabolic.Capacity.continuation d, (U j z : EReal) ≤ v z + (ε : EReal)) ∧
      (∀ z ∈ PParabolic.Capacity.continuation d,
        (⨅ j, (U j z : EReal)) = PParabolic.Supersolutions.Comparison.pointwiseReduction p
          (PParabolic.Capacity.continuation d) (PParabolic.Capacity.obstacle d) z) ∧
      (∀ z ∈ PParabolic.Capacity.continuation d, Tendsto (fun j => (U j z : EReal)) atTop
        (𝓝 (PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Capacity.continuation d) (PParabolic.Capacity.obstacle d) z))) ∧
      (∀ᵐ z ∂volume.restrict (PParabolic.Capacity.continuation d),
        (⨅ j, (U j z : EReal)) = PParabolic.balayage p d.radius d.bottom
          (PParabolic.Capacity.obstacle d) z) ∧
      (∀ᵐ z ∂volume.restrict (PParabolic.Capacity.continuation d),
        Tendsto (fun j => U j z) atTop (𝓝
          (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal)) ∧
      PParabolic.IsWeakSupersolutionWith p (PParabolic.Capacity.continuation d)
        (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal) H ∧
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ PParabolic.Capacity.continuation d →
        Tendsto (fun j => eLpNorm (fun z => PParabolic.Equation.pFlux p (G j z) - PParabolic.Equation.pFlux p (H z)) 1
          (volume.restrict K)) atTop (𝓝 0)) ∧
      ∃ (μ : Measure (PParabolic.Capacity.continuation d)) (ν : ℕ → Measure (PParabolic.Capacity.continuation d)),
        IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
        (∀ j, IsLocallyFiniteMeasure (ν j) ∧ Measure.Regular (ν j)) ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation d),
          (∫ z in PParabolic.Capacity.continuation d, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal)
            H φ.val z) = ∫ z : PParabolic.Capacity.continuation d, φ.val z.val ∂μ) ∧
        (∀ j, ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation d),
          (∫ z in PParabolic.Capacity.continuation d, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (U j) (G j) φ.val z) = ∫ z : PParabolic.Capacity.continuation d, φ.val z.val ∂ν j) ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation d),
          Tendsto (fun j => ∫ z : PParabolic.Capacity.continuation d, φ.val z.val ∂ν j) atTop
            (𝓝 (∫ z : PParabolic.Capacity.continuation d, φ.val z.val ∂μ)) := by
  classical
  obtain ⟨h,S,U,hS,hSΩ,hh,hanti,hrecursive,hevent,hdata,hmono,hBelow⟩ :=
    PParabolic.Capacity.Internal.Necessity.compactPotential_recursive_cutoff_family hn p hp d
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Capacity.continuation d
  let ψ : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z => d.height * h j z
  let PE : PParabolic.Space n × ℝ → EReal :=
    PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d)
  let P : PParabolic.Space n × ℝ → ℝ := fun z => (PE z).toReal
  have hΩ : IsOpen Ω := (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi
  have hKΩ : d.compactSet ⊆ Ω := by
    intro z hz
    exact ⟨(d.subset hz).1, (d.subset hz).2.1⟩
  have hUleast (j : ℕ) := (hdata j).2.2.2.2.1
  have hShiftSuper (v : PParabolic.Space n × ℝ → EReal)
      (hv : PParabolic.IsSuperparabolic p Ω v) (c : ℝ) :
      PParabolic.IsSuperparabolic p Ω (fun z => v z + (c : EReal)) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact hv.1.add' continuousOn_const.lowerSemicontinuousOn fun z hz =>
        EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot c)) (Or.inl (hv.2.1 z hz))
    · intro z hz hbot
      have hiff := EReal.add_eq_bot_iff.mp hbot
      rcases hiff with h | h
      · exact hv.2.1 z hz h
      · exact EReal.coe_ne_bot c h
    · apply hv.2.2.1.trans
      apply closure_mono
      rintro z ⟨hz,hfinite⟩
      refine ⟨hz,?_⟩
      intro htop
      have hcoe : ((v z).toReal : EReal) = v z := EReal.coe_toReal hfinite (hv.2.1 z hz)
      have heq : v z + (c : EReal) = ((v z).toReal + c : ℝ) := by
        rw [EReal.coe_add,hcoe]
      change v z + (c : EReal) = ⊤ at htop
      rw [heq] at htop
      exact (EReal.coe_ne_top _) htop
    · intro a b s t hab hst hcl q hcont hpar hbd z hz
      let Q := PParabolic.Analysis.Comparison.comparisonBox a b s t
      have hpar' : PParabolic.IsPParabolic p
          (PParabolic.spaceTimeCylinder (PParabolic.Analysis.Comparison.spatialBox a b) s t)
          (fun y => q y - c) := by
        change PParabolic.IsPParabolic p Q q at hpar
        refine ⟨(hcont.sub continuousOn_const).mono subset_closure, ?_⟩
        simpa only [Q, sub_eq_add_neg] using
          PParabolic.Obstacle.Internal.Comparison.weak_solution_add_constant_source hpar.2 (-c)
      have hbd' : ∀ y ∈ PParabolic.Analysis.Comparison.comparisonBoundary a b s t,
          ((q y - c : ℝ) : EReal) ≤ v y := by
        intro y hy
        have hyU := hcl
          (PParabolic.Supersolutions.Internal.Comparison.comparisonBoundary_subset_closure_box a b s t hst hy)
        by_cases hyTop : v y = ⊤
        · simp [hyTop]
        · have hyBot := hv.2.1 y hyU
          have hcoe : ((v y).toReal : EReal) = v y := EReal.coe_toReal hyTop hyBot
          have hsum : v y + (c : EReal) = ((v y).toReal + c : ℝ) := by
            rw [EReal.coe_add,hcoe]
          have hbdCast : (q y : EReal) ≤ ((v y).toReal + c : ℝ) := by
            rw [EReal.coe_add,hcoe]
            exact hbd y hy
          have hreal : q y ≤ (v y).toReal + c := EReal.coe_le_coe_iff.mp hbdCast
          have hsub : q y - c ≤ (v y).toReal := by linarith
          have hcast : ((q y - c : ℝ) : EReal) ≤ (((v y).toReal : ℝ) : EReal) :=
            EReal.coe_le_coe_iff.mpr hsub
          rw [hcoe] at hcast
          exact hcast
      have hinside := hv.2.2.2 a b s t hab hst hcl (fun y => q y-c)
        (hcont.sub continuousOn_const) hpar' hbd' z hz
      by_cases hzTop : v z = ⊤
      · simp [hzTop]
      · have hzBot := hv.2.1 z (hcl (subset_closure hz))
        have hcoe : ((v z).toReal : EReal) = v z := EReal.coe_toReal hzTop hzBot
        have hsum : v z + (c : EReal) = ((v z).toReal + c : ℝ) := by
          rw [EReal.coe_add,hcoe]
        have hinsideCast : ((q z-c : ℝ) : EReal) ≤ (((v z).toReal : ℝ) : EReal) := by
          rw [hcoe]
          exact hinside
        have hsub : q z-c ≤ (v z).toReal := EReal.coe_le_coe_iff.mp hinsideCast
        change (q z : EReal) ≤ v z + (c : EReal)
        rw [hsum]
        exact EReal.coe_le_coe_iff.mpr (by linarith)
  have hShiftMajor (v : PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω (PParabolic.Capacity.obstacle d))
      (ε : ℝ) (hε : 0 < ε) (O : Set (PParabolic.Space n × ℝ)) (j : ℕ)
      (hSupport : tsupport (ψ j) ⊆ O)
      (hLower : ∀ y, y ∈ O → (d.height - ε : EReal) < v.val y) :
      (fun y => v.val y + (ε : EReal)) ∈
        PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω (ψ j) := by
    refine ⟨hShiftSuper v.val v.property.1 ε, ?_⟩
    intro y hy
    have hv := v.property.2 y hy
    have hnonneg : (0 : EReal) ≤ v.val y + (ε : EReal) :=
      add_nonneg hv.1 (EReal.coe_le_coe_iff.mpr hε.le)
    refine ⟨hnonneg,?_⟩
    by_cases hymem : y ∈ tsupport (ψ j)
    · have hyO := hSupport hymem
      by_cases hyTop : v.val y = ⊤
      · simp [hyTop]
      · have hyBot := v.property.1.2.1 y hy
        have hcoe : ((v.val y).toReal : EReal) = v.val y :=
          EReal.coe_toReal hyTop hyBot
        have hstrict : d.height - ε < (v.val y).toReal := by
          apply EReal.coe_lt_coe_iff.mp
          rw [hcoe]
          exact hLower y hyO
        have hψupper : ψ j y ≤ d.height := by
          dsimp [ψ]
          calc
            d.height * h j y ≤ d.height * 1 :=
              mul_le_mul_of_nonneg_left ((hh j).2.2.2.2 y).2 d.height_pos.le
            _ = d.height := by ring
        have hreal : ψ j y ≤ (v.val y).toReal + ε := by linarith [hψupper,hstrict]
        have hsum : v.val y + (ε : EReal) = ((v.val y).toReal + ε : ℝ) := by
          rw [EReal.coe_add,hcoe]
        have hcast : (ψ j y : EReal) ≤ ((v.val y).toReal + ε : ℝ) :=
          EReal.coe_le_coe_iff.mpr hreal
        rw [← hsum] at hcast
        exact hcast
    · have hzero : ψ j y = 0 := by
        by_contra hne
        have hySupport : y ∈ Function.support (ψ j) := (Function.mem_support).mpr hne
        exact hymem (subset_tsupport (f := ψ j) hySupport)
      simpa only [hzero,EReal.coe_zero] using hnonneg
  have hClaim (v : PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω (PParabolic.Capacity.obstacle d))
      (ε : ℝ) (hε : 0 < ε) :
      ∃ O : Set (PParabolic.Space n × ℝ), IsOpen O ∧ d.compactSet ⊆ O ∧ O ⊆ Ω ∧
        (∀ y ∈ O, (d.height - ε : EReal) < v.val y) ∧
        ∀ᶠ j in atTop, tsupport (h j) ⊆ O ∧
          (fun y => v.val y + (ε : EReal)) ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω (ψ j) ∧
          ∀ z ∈ Ω, (U j z : EReal) ≤ v.val z + (ε : EReal) := by
    let O : Set (PParabolic.Space n × ℝ) := Ω ∩ {y | (d.height - ε : EReal) < v.val y}
    have hOopen : IsOpen O := by
      apply isOpen_iff_mem_nhds.mpr
      intro y hy
      have hsc := (lowerSemicontinuousWithinAt_iff.mp (v.property.1.1 y hy.1))
        (d.height - ε : EReal) hy.2
      have hsc' : ∀ᶠ w in 𝓝 y, (d.height - ε : EReal) < v.val w := by
        simpa only [hΩ.nhdsWithin_eq hy.1] using hsc
      filter_upwards [hΩ.mem_nhds hy.1,hsc'] with w hwΩ hwv
      exact ⟨hwΩ,hwv⟩
    have hKO : d.compactSet ⊆ O := by
      intro y hy
      have hyΩ := hKΩ hy
      have hv := v.property.2 y hyΩ
      have hobs : PParabolic.Capacity.obstacle d y = d.height := by simp [PParabolic.Capacity.obstacle,hy]
      rw [hobs] at hv
      exact ⟨hyΩ,(EReal.coe_lt_coe_iff.mpr (sub_lt_self _ hε)).trans_le hv.2⟩
    refine ⟨O,hOopen,hKO,inter_subset_left,(fun _ hy => hy.2),?_⟩
    filter_upwards [hevent O hOopen hKO] with j hj
    have hs : tsupport (ψ j) ⊆ O := tsupport_mul_subset_right.trans hj
    have hm := hShiftMajor v ε hε O j hs (fun _ hy => hy.2)
    exact ⟨hj,hm,fun z hz => hUleast j _ hm z hz⟩
  have hEventually (v : PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω (PParabolic.Capacity.obstacle d))
      (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ j in atTop, ∀ z ∈ Ω, (U j z : EReal) ≤ v.val z + (ε : EReal) := by
    obtain ⟨O,hO,hKO,hOΩ,hLower,hEv⟩ := hClaim v ε hε
    filter_upwards [hEv] with j hj
    exact hj.2.2
  have hLimitLe (v : PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω (PParabolic.Capacity.obstacle d))
      (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      (⨅ j, (U j z : EReal)) ≤ v.val z := by
    apply le_of_not_gt
    intro hgt
    obtain ⟨c,hvc,hcW⟩ := EReal.exists_between_coe_real hgt
    have hvTop : v.val z ≠ ⊤ := by
      intro htop
      rw [htop] at hvc
      exact (not_lt_of_ge le_top) hvc
    have hvBot := v.property.1.2.1 z hz
    have hvcoe : ((v.val z).toReal : EReal) = v.val z := EReal.coe_toReal hvTop hvBot
    have hvcReal : (v.val z).toReal < c := by
      apply EReal.coe_lt_coe_iff.mp
      rw [hvcoe]
      exact hvc
    let ε : ℝ := (c - (v.val z).toReal) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hEv := hEventually v ε hε
    obtain ⟨j,hj⟩ := Filter.eventually_atTop.mp hEv
    have hsum : v.val z + (ε : EReal) = ((v.val z).toReal + ε : ℝ) := by
      rw [EReal.coe_add,hvcoe]
    have hsmall : v.val z + (ε : EReal) < (c : EReal) := by
      rw [hsum]
      apply EReal.coe_lt_coe_iff.mpr
      dsimp [ε]
      linarith
    have hstep : (⨅ k, (U k z : EReal)) ≤ v.val z + (ε : EReal) :=
      (iInf_le (fun k => (U k z : EReal)) j).trans (hj j le_rfl z hz)
    exact (lt_irrefl (c : EReal)) (lt_trans (lt_of_lt_of_le hcW hstep) hsmall)
  have hraw (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      (⨅ j, (U j z : EReal)) = PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (PParabolic.Capacity.obstacle d) z := by
    apply le_antisymm
    · change (⨅ j, (U j z : EReal)) ≤
        ⨅ v : PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω (PParabolic.Capacity.obstacle d), v.val z
      exact le_iInf (fun v => hLimitLe v z hz)
    · exact le_iInf (fun j => hBelow j z hz)
  have hObstacleBounds (z : PParabolic.Space n × ℝ) :
      0 ≤ PParabolic.Capacity.obstacle d z ∧ PParabolic.Capacity.obstacle d z ≤ d.height := by
    by_cases hz : z ∈ d.compactSet
    · simp [PParabolic.Capacity.obstacle,hz,d.height_pos.le]
    · simp [PParabolic.Capacity.obstacle,hz,d.height_pos.le]
  have hBoundedRed := PParabolic.Obstacle.Internal.Comparison.bounded_reduction_source p Ω hΩ d.height
    d.height_pos.le (PParabolic.Capacity.obstacle d) (fun z _ => hObstacleBounds z)
  have hBoundedEnv := PParabolic.Capacity.Internal.Legacy.Comparison.bounded_reduction_envelope_source hn p hp Ω hΩ
    d.height d.height_pos.le (PParabolic.Capacity.obstacle d) (fun z _ => hObstacleBounds z)
  have hRegEq (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      PParabolic.Analysis.Comparison.lowerRegularization Ω
          (PParabolic.Obstacle.Comparison.boundedPointwiseReduction p Ω (PParabolic.Capacity.obstacle d) d.height) z =
        PParabolic.Analysis.Comparison.lowerRegularization Ω
          (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (PParabolic.Capacity.obstacle d)) z := by
    unfold PParabolic.Analysis.Comparison.lowerRegularization
    congr 1
    funext r
    unfold PParabolic.Analysis.Internal.Comparison.ballInfimum
    congr 1
    funext y
    exact hBoundedRed.2.2.1 y.val (r.property.2 y.property)
  have hBalEq (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      PParabolic.boundedBalayage p Ω (PParabolic.Capacity.obstacle d) d.height z = PE z := by
    calc
      PParabolic.boundedBalayage p Ω (PParabolic.Capacity.obstacle d) d.height z =
          PParabolic.Obstacle.Internal.Comparison.compactLowerRegularization Ω
            (PParabolic.Obstacle.Comparison.boundedPointwiseReduction p Ω (PParabolic.Capacity.obstacle d) d.height) z := rfl
      _ = PParabolic.Analysis.Comparison.lowerRegularization Ω
          (PParabolic.Obstacle.Comparison.boundedPointwiseReduction p Ω (PParabolic.Capacity.obstacle d) d.height) z :=
        hBoundedRed.2.2.2.1 _ z hz
      _ = PParabolic.Analysis.Comparison.lowerRegularization Ω
          (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (PParabolic.Capacity.obstacle d)) z := hRegEq z hz
      _ = PE z := rfl
  have hRawLimitAE : ∀ᵐ z ∂volume.restrict Ω,
      (⨅ j, (U j z : EReal)) = PE z := by
    filter_upwards [hBoundedEnv.2.1, ae_restrict_mem hΩ.measurableSet] with z hEnv hz
    calc
      (⨅ j, (U j z : EReal)) =
          PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (PParabolic.Capacity.obstacle d) z := hraw z hz
      _ = PParabolic.Obstacle.Comparison.boundedPointwiseReduction p Ω (PParabolic.Capacity.obstacle d) d.height z :=
        (hBoundedRed.2.2.1 z hz).symm
      _ = PParabolic.boundedBalayage p Ω (PParabolic.Capacity.obstacle d) d.height z := hEnv.symm
      _ = PE z := hBalEq z hz
  have hERange (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      0 ≤ PE z ∧ PE z ≤ (d.height : EReal) := by
    simpa only [PE,PParabolic.Capacity.reducedContinuation] using
      (PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_bounds p d).2.2.2.1 ⟨z,hz⟩
  have hPcast (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      ((P z : ℝ) : EReal) = PE z := by
    dsimp [P]
    apply EReal.coe_toReal
    · exact ne_top_of_le_ne_top (EReal.coe_ne_top d.height) (hERange z hz).2
    · exact ne_of_gt ((EReal.bot_lt_coe 0).trans_le (hERange z hz).1)
  have hweak (j : ℕ) := (hdata j).2.1
  have hrange (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) := (hdata j).2.2.1 z hz
  have hrawG (j : ℕ) : PParabolic.IsWeakSupersolutionWith p Ω
      (U j) (Classical.choose
        ((PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw p Ω hΩ (U j)).mp (hweak j))) :=
    Classical.choose_spec
      ((PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw p Ω hΩ (U j)).mp (hweak j))
  let G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun j => Classical.choose
    ((PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw p Ω hΩ (U j)).mp (hweak j))
  have hRaw (j : ℕ) : PParabolic.IsWeakSupersolutionWith p Ω (U j) (G j) :=
    hrawG j
  have hBounds (j : ℕ) : ∀ᵐ z ∂volume.restrict Ω, 0 ≤ U j z ∧ U j z ≤ d.height := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz
    exact ⟨(hrange j z hz).1,(hrange j z hz).2.1⟩
  have hAntitone (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) : Antitone (fun j => U j z) := by
    apply antitone_nat_of_succ_le
    intro j
    exact hmono j z hz
  have hBdd (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) : BddBelow (Set.range fun j => U j z) := by
    refine ⟨0,?_⟩
    rintro y ⟨j,rfl⟩
    exact (hrange j z hz).1
  have hCastInf (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      ((sInf (Set.range fun j => U j z) : ℝ) : EReal) = ⨅ j, (U j z : EReal) := by
    apply le_antisymm
    · exact le_iInf fun j => EReal.coe_le_coe_iff.mpr
        (csInf_le (hBdd z hz) ⟨j,rfl⟩)
    · apply le_of_not_gt
      intro hgt
      obtain ⟨c,hc,hc'⟩ := EReal.exists_between_coe_real hgt
      have hcle : c ≤ sInf (Set.range fun j => U j z) := by
        apply le_csInf (Set.range_nonempty fun j => U j z)
        rintro y ⟨j,rfl⟩
        exact EReal.coe_le_coe_iff.mp (hc'.le.trans (iInf_le _ j))
      exact (not_lt_of_ge hcle) (EReal.coe_lt_coe_iff.mp hc)
  have hPointLimit (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      Tendsto (fun j => (U j z : EReal)) atTop
        (𝓝 (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (PParabolic.Capacity.obstacle d) z)) := by
    have ht := EReal.tendsto_coe.mpr (tendsto_atTop_ciInf (hAntitone z hz) (hBdd z hz))
    change Tendsto (fun j => (U j z : EReal)) atTop
      (𝓝 ((sInf (Set.range fun j => U j z) : ℝ) : EReal)) at ht
    rw [hCastInf z hz, hraw z hz] at ht
    exact ht
  have hLimitAE : ∀ᵐ z ∂volume.restrict Ω,
      Tendsto (fun j => U j z) atTop (𝓝 (P z)) := by
    filter_upwards [hRawLimitAE,ae_restrict_mem hΩ.measurableSet] with z hlim hz
    have hrealEq : sInf (Set.range fun j => U j z) = P z := by
      have hcast : ((sInf (Set.range fun j => U j z) : ℝ) : EReal) = (P z : EReal) := by
        calc
          _ = ⨅ j, (U j z : EReal) := hCastInf z hz
          _ = PE z := hlim
          _ = (P z : EReal) := (hPcast z hz).symm
      exact_mod_cast hcast
    have hseq := tendsto_atTop_ciInf (hAntitone z hz) (hBdd z hz)
    have hrealEq' : (⨅ j, U j z) = P z := by
      change sInf (Set.range fun j => U j z) = P z
      exact hrealEq
    rw [hrealEq'] at hseq
    exact hseq
  obtain ⟨H,hRawLimit,hLimitData⟩ :=
    PParabolic.Regularity.Internal.Legacy.LocalEnergy.Weak.bounded_supersolution_limit_source hn p Ω hΩ d.height U G P
      hRaw hBounds hLimitAE
  rcases hLimitData.2 with ⟨μ,ν,hμloc,hμreg,hνregular,hμrep,hνrep,hTestLimit,_hMass⟩
  refine ⟨h,S,U,G,H,hS,hSΩ,hh,hanti,hrecursive,hevent,?_,?_,hRaw,hmono,?_,hraw,hPointLimit,hRawLimitAE,hLimitAE,hRawLimit,?_,μ,ν,
    hμloc,hμreg,hνregular,?_,?_,hTestLimit⟩
  · intro j
    exact ⟨(hdata j).1,(hdata j).2.2.1⟩
  · intro j z hz
    exact (hdata j).2.2.2.2.2 z hz
  · intro v hv ε hε
    exact hClaim ⟨v,hv⟩ ε hε
  · intro K hK hKΩ
    exact (hLimitData.1 K hK hKΩ).2.2.2.2.2.2.2.2.1
  · intro φ
    exact (hμrep φ).2.2
  · intro j φ
    exact (hνrep j φ).2.2

end Wiener.Necessity
end
