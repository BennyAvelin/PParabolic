/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialCommonBounds
public import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialRecursiveLimit
public import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialRecursiveCutoffs
public import PParabolic.Obstacle.Penalty.Necessity.CompactPotentialPenaltyIdentification
public import PParabolic.Capacity.Infrastructure.Necessity.BoxContact
public import PParabolic.Existence.Reaction.HorizonCompatibilityProvider
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set MeasureTheory Filter Wiener Wiener.Comparison Wiener.LocalEnergy.Weak Wiener.Evolution Wiener.Evolution.Penalty
open scoped Topology ENNReal ContDiff
/-- The complete local source-energy paragraph for one canonical cutoff family,
including its raw source limit and compatible finite-horizon realizations. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.compactPotential_source_energy_paragraph {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) :
    ∃ (h : ℕ → PParabolic.Space n × ℝ → ℝ) (S : Set (PParabolic.Space n × ℝ))
      (U : ℕ → PParabolic.Space n × ℝ → ℝ),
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
        PParabolic.IsWeakSupersolution p (PParabolic.Capacity.continuation d) (U j) ∧
        (∀ z ∈ PParabolic.Capacity.continuation d, 0 ≤ U j z ∧ U j z ≤ d.height ∧
          d.height * h j z ≤ U j z) ∧
        PParabolic.IsSuperparabolic p (PParabolic.Capacity.continuation d) (fun z => (U j z : EReal)) ∧
        (∀ v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p (PParabolic.Capacity.continuation d)
            (fun z => d.height * h j z),
          ∀ z ∈ PParabolic.Capacity.continuation d, (U j z : EReal) ≤ v z) ∧
        (∀ z ∈ PParabolic.Capacity.continuation d,
          PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Capacity.continuation d)
            (fun z => d.height * h j z) z = (U j z : EReal))) ∧
      (∀ j z, z ∈ PParabolic.Capacity.continuation d → U (j+1) z ≤ U j z) ∧
      (∀ j z, z ∈ PParabolic.Capacity.continuation d →
        PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Capacity.continuation d) (PParabolic.Capacity.obstacle d) z ≤
          (U j z : EReal)) ∧
      (∀ z ∈ PParabolic.Capacity.continuation d,
        (⨅ j, (U j z : EReal)) =
          PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Capacity.continuation d) (PParabolic.Capacity.obstacle d) z) ∧
      (∀ᵐ z ∂volume.restrict (PParabolic.Capacity.continuation d),
        (⨅ j, (U j z : EReal)) =
          PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z) ∧
      (∃ B : ℝ, 0 ≤ B ∧ ∀ j, ∃ μ : Measure (PParabolic.Capacity.continuation d),
        IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
        (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.continuation d) (U j) G ∧
          ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation d),
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) G φ.val) (volume.restrict (PParabolic.Capacity.continuation d)) ∧
            (∫ y in PParabolic.Capacity.continuation d, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) G φ.val y) =
              ∫ y : PParabolic.Capacity.continuation d, φ.val y.val ∂μ) ∧
        (∀ ν : Measure (PParabolic.Capacity.continuation d), IsLocallyFiniteMeasure ν → Measure.Regular ν →
          (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
            PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.continuation d) (U j) G ∧
            ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation d),
              Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) G φ.val) (volume.restrict (PParabolic.Capacity.continuation d)) ∧
              (∫ y in PParabolic.Capacity.continuation d, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) G φ.val y) =
                ∫ y : PParabolic.Capacity.continuation d, φ.val y.val ∂ν) → ν = μ) ∧
        μ (Subtype.val ⁻¹' S) ≤ ENNReal.ofReal B ∧
        (∀ T : ℝ, d.bottom < T → ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom T) (U j) H ∧
          Integrable (fun y => ‖H y‖ ^ p.val)
            (volume.restrict (PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom T)) ∧
          (∫ y in PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom T, ‖H y‖ ^ p.val) ≤
            d.height * (μ (Subtype.val ⁻¹' S)).toReal ∧
          (∫ t in Ioo d.bottom T, ∫ x in PParabolic.euclideanBall d.radius, ‖H (x,t)‖ ^ p.val) =
            (∫ y in PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom T, ‖H y‖ ^ p.val) ∧
          (∫ t in Ioo d.bottom T, ∫ x in PParabolic.euclideanBall d.radius, ‖H (x,t)‖ ^ p.val) ≤
            d.height * (μ (Subtype.val ⁻¹' S)).toReal)) ∧
      (∃ r ε : ℝ, 0 < r ∧ r < d.radius ∧ 0 < ε ∧
        (∀ j y, y ∈ tsupport (h j) → y.1 ∈ PParabolic.euclideanBall r) ∧
        (∀ j y, y ∈ PParabolic.Capacity.continuation d →
          0 ≤ U j y ∧ U j y ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap p d.height r d.radius y.1) ∧
        (∀ y ∈ PParabolic.Capacity.continuation d,
          0 ≤ (PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Capacity.continuation d) (PParabolic.Capacity.obstacle d) y).toReal ∧
          (PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Capacity.continuation d) (PParabolic.Capacity.obstacle d) y).toReal ≤
            PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap p d.height r d.radius y.1 ∧
          0 ≤ (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) y).toReal ∧
          (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) y).toReal ≤
            PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap p d.height r d.radius y.1) ∧
        (∀ x ∈ PParabolic.euclideanBall d.radius, ∀ t ∈ Ioo d.bottom (d.bottom+ε),
          (∀ j, d.height * h j (x,t) = 0 ∧ U j (x,t) = 0) ∧
          PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Capacity.continuation d) (PParabolic.Capacity.obstacle d) (x,t) = 0 ∧
          PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) (x,t) = 0 ∧
          (⨅ j, (U j (x,t) : EReal)) = 0 ∧
          PParabolic.Analysis.Comparison.lowerRegularization (PParabolic.Capacity.continuation d)
            (PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Capacity.continuation d) (PParabolic.Capacity.obstacle d))
              (x,t) = 0)) ∧
      (∀ j, (∀ T : ℝ, d.bottom < T →
        ∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall (n := n) d.radius),
          MemLp w p.q (volume.restrict (Ioo d.bottom T)) ∧
          ∀ᵐ t ∂volume.restrict (Ioo d.bottom T),
            ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall d.radius)]
              fun x => U j (x,t)) ∧
        (∀ T : ℝ, d.bottom < T →
          tsupport (fun y => d.height * h j y) ⊆ PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom T →
          ∀ y ∈ PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom T,
            PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom T)
              (fun z => d.height * h j z) y = (U j y : EReal))) ∧
      (∀ T : ℝ, d.bottom < T →
        ∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall (n := n) d.radius),
          MemLp w p.q (volume.restrict (Ioo d.bottom T)) ∧
          ∀ᵐ t ∂volume.restrict (Ioo d.bottom T),
            ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall d.radius)]
              fun x => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) (x,t)).toReal) ∧
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ x ∈ PParabolic.euclideanBall d.radius, d.radius-δ < PParabolic.spatialLength x →
          ∀ t : ℝ, d.bottom < t →
            |(PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) (x,t)).toReal| < ε) ∧
      ((∃ (L : (j : ℕ) → (T : ℝ) → d.bottom < T → ℝ)
          (hL : ∀ j T hT, d.bottom < L j T hT)
          (hpE : ∀ _j _T _hT, 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
          (u : ∀ j T (hT : d.bottom < T), ℕ → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall d.radius)
            d.bottom (L j T hT))
          (v : ∀ _j T (_hT : d.bottom < T), ℕ → PParabolic.Space n × ℝ → ℝ)
          (V : ∀ _j T (_hT : d.bottom < T), PParabolic.Space n × ℝ → ℝ),
        (∀ j T hT,
          T < L j T hT ∧
          tsupport (fun z => d.height * h j z) ⊆
            PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom (L j T hT) ∧
          (∀ k, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall d.radius)
            (PParabolic.Analysis.isBounded_euclideanBall d.radius) (hpE j T hT) (hL j T hT) 0
            (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (k+1)
              (fun z => d.height * h j z)) (u j T hT k)) ∧
          (∀ k, ContinuousOn (v j T hT k)
              (closure (PParabolic.euclideanBall d.radius) ×ˢ Icc d.bottom (L j T hT)) ∧
            ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime d.bottom (L j T hT),
              ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall d.radius),
                v j T hT k (x,t.val) = u j T hT k t x) ∧
          TendstoUniformlyOn (v j T hT) (V j T hT) atTop
            (closure (PParabolic.euclideanBall d.radius) ×ˢ Icc d.bottom (L j T hT)) ∧
          ContinuousOn (V j T hT)
            (closure (PParabolic.euclideanBall d.radius) ×ˢ Ici d.bottom) ∧
          PParabolic.IsWeakSupersolution p (PParabolic.Capacity.continuation d)
            (V j T hT) ∧
          (∀ z ∈ PParabolic.Capacity.continuation d,
            0 ≤ V j T hT z ∧ V j T hT z ≤ d.height ∧
              d.height * h j z ≤ V j T hT z) ∧
          (∀ z ∈ PParabolic.Capacity.continuation d,
            (V j T hT z : EReal) =
              PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Capacity.continuation d)
                (fun y => d.height * h j y) z) ∧
          (∀ z ∈ PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom (L j T hT),
            (V j T hT z : EReal) = PParabolic.Supersolutions.Comparison.pointwiseReduction p
              (PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom (L j T hT))
              (fun y => d.height * h j y) z) ∧
          (∀ z ∈ PParabolic.Capacity.continuation d, V j T hT z = U j z)) ∧
        (∀ j T1 T2 (hT1 : d.bottom < T1) (hT2 : d.bottom < T2) k,
          (∀ (h12 : L j T1 hT1 ≤ L j T2 hT2),
            ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime d.bottom (L j T1 hT1),
              u j T1 hT1 k t =
                u j T2 hT2 k
                  (PParabolic.Existence.Internal.Evolution.horizonClosedTimeInclusion (b := d.bottom)
                    (T₁ := L j T1 hT1) (T₂ := L j T2 hT2)
                    h12 t)) ∧
          (∀ (h21 : L j T2 hT2 ≤ L j T1 hT1),
            ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime d.bottom (L j T2 hT2),
              u j T1 hT1 k
                (PParabolic.Existence.Internal.Evolution.horizonClosedTimeInclusion (b := d.bottom)
                  (T₁ := L j T2 hT2) (T₂ := L j T1 hT1)
                  h21 t) =
                u j T2 hT2 k t))) ∧
       (∀ j T1 T2 (_hT1 : d.bottom < T1) (_hT2 : d.bottom < T2)
          (V1 V2 : PParabolic.Space n × ℝ → ℝ),
          ContinuousOn V1 (closure (PParabolic.euclideanBall d.radius) ×ˢ Ici d.bottom) →
          ContinuousOn V2 (closure (PParabolic.euclideanBall d.radius) ×ˢ Ici d.bottom) →
          EqOn V1 (U j) (PParabolic.Capacity.continuation d) →
          EqOn V2 (U j) (PParabolic.Capacity.continuation d) →
          EqOn V1 V2
            (closure (PParabolic.euclideanBall d.radius) ×ˢ Icc d.bottom (min T1 T2)))) := by
  classical
  obtain ⟨h,S,U,hS,hSΩ,hh,hanti,hrec,hevent,hdata,hmono,hrawle,
    hEnergy,hCap,hTrace,hPtrace,hPboundary⟩ :=
    PParabolic.Capacity.Internal.Necessity.compactPotential_energy_cap_and_trace hn p hp d
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Capacity.continuation d
  let ψ : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z => d.height * h j z
  have hΩ : IsOpen Ω := (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi
  have hKΩ : d.compactSet ⊆ Ω := by
    intro z hz
    exact ⟨(d.subset hz).1, (d.subset hz).2.1⟩
  have hUleast (j : ℕ) := (hdata j).2.2.2.2.1
  have hShiftMajor (v : PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω (PParabolic.Capacity.obstacle d))
      (ε : ℝ) (hε : 0 < ε) (O : Set (PParabolic.Space n × ℝ)) (j : ℕ)
      (hSupport : tsupport (ψ j) ⊆ O)
      (hLower : ∀ y, y ∈ O → (d.height - ε : EReal) < v.val y) :
      (fun y => v.val y + (ε : EReal)) ∈
        PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω (ψ j) := by
    refine ⟨PParabolic.Capacity.Internal.Necessity.superparabolic_add_constant_source (c := ε) v.property.1, ?_⟩
    intro y hy
    have hv := v.property.2 y hy
    have hnonneg : (0 : EReal) ≤ v.val y + (ε : EReal) :=
      add_nonneg hv.1 (EReal.coe_le_coe_iff.mpr hε.le)
    refine ⟨hnonneg, ?_⟩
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
  have hRaw (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      (⨅ j, (U j z : EReal)) =
        PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (PParabolic.Capacity.obstacle d) z := by
    apply le_antisymm
    · change (⨅ j, (U j z : EReal)) ≤
        ⨅ v : PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω (PParabolic.Capacity.obstacle d), v.val z
      exact le_iInf (fun v => hLimitLe v z hz)
    · exact le_iInf (fun j => hrawle j z hz)
  have hObstacleBounds (z : PParabolic.Space n × ℝ) :
      0 ≤ PParabolic.Capacity.obstacle d z ∧ PParabolic.Capacity.obstacle d z ≤ d.height := by
    by_cases hz : z ∈ d.compactSet
    · simp [PParabolic.Capacity.obstacle,hz,d.height_pos.le]
    · simp [PParabolic.Capacity.obstacle,hz,d.height_pos.le]
  have hBoundedRed := PParabolic.Obstacle.Internal.Comparison.bounded_reduction_source p Ω hΩ
    d.height d.height_pos.le (PParabolic.Capacity.obstacle d) (fun z _ => hObstacleBounds z)
  have hBoundedEnv := PParabolic.Capacity.Internal.Legacy.Comparison.bounded_reduction_envelope_source hn p hp Ω hΩ
    d.height d.height_pos.le (PParabolic.Capacity.obstacle d) (fun z _ => hObstacleBounds z)
  rcases hBoundedRed with ⟨_,_,hRedEq,hEnvReg,_⟩
  rcases hBoundedEnv with ⟨_,hEnvelopeAE,_⟩
  have hRegEq (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      PParabolic.Analysis.Comparison.lowerRegularization Ω
          (PParabolic.Obstacle.Comparison.boundedPointwiseReduction p Ω (PParabolic.Capacity.obstacle d) d.height) z =
        PParabolic.Analysis.Comparison.lowerRegularization Ω
          (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (PParabolic.Capacity.obstacle d)) z := by
    unfold PParabolic.Analysis.Comparison.lowerRegularization
    congr 1
    funext ρ
    unfold PParabolic.Analysis.Internal.Comparison.ballInfimum
    congr 1
    funext y
    exact hRedEq y.val (ρ.property.2 y.property)
  have hRawCanonical : ∀ᵐ z ∂volume.restrict Ω,
      (⨅ j, (U j z : EReal)) =
        PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z := by
    filter_upwards [hEnvelopeAE, ae_restrict_mem hΩ.measurableSet] with z hEnv hz
    calc
      (⨅ j, (U j z : EReal)) =
          PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (PParabolic.Capacity.obstacle d) z := hRaw z hz
      _ = PParabolic.Obstacle.Comparison.boundedPointwiseReduction p Ω (PParabolic.Capacity.obstacle d) d.height z :=
        (hRedEq z hz).symm
      _ = PParabolic.boundedBalayage p Ω (PParabolic.Capacity.obstacle d) d.height z := hEnv.symm
      _ = PParabolic.Obstacle.Internal.Comparison.compactLowerRegularization Ω
          (PParabolic.Obstacle.Comparison.boundedPointwiseReduction p Ω (PParabolic.Capacity.obstacle d) d.height) z := rfl
      _ = PParabolic.Analysis.Comparison.lowerRegularization Ω
          (PParabolic.Obstacle.Comparison.boundedPointwiseReduction p Ω (PParabolic.Capacity.obstacle d) d.height) z :=
        hEnvReg _ z hz
      _ = PParabolic.Analysis.Comparison.lowerRegularization Ω
          (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (PParabolic.Capacity.obstacle d)) z := hRegEq z hz
      _ = PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z := rfl
  obtain ⟨r,ε,hr,hrR,hε,hSr,hUcap,hSourceBound,hStrip⟩ := hCap
  have hStripRaw : ∀ x ∈ PParabolic.euclideanBall d.radius,
      ∀ t ∈ Ioo d.bottom (d.bottom + ε),
        (⨅ j, (U j (x,t) : EReal)) = 0 ∧
        PParabolic.Analysis.Comparison.lowerRegularization Ω
          (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (PParabolic.Capacity.obstacle d)) (x,t) = 0 := by
    intro x hx t ht
    have hs := hStrip x hx t ht
    constructor
    · have hzero : ∀ j, (U j (x,t) : EReal) = 0 := fun j => by
        exact congrArg (fun q : ℝ => (q : EReal)) (hs.1 j).2
      simp [hzero]
    · change PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) (x,t) = 0
      exact hs.2.2
  obtain ⟨M,hM⟩ := (hS.image continuous_snd).bddAbove
  let Tbase : ℝ := max d.bottom M + 1
  have hbase : d.bottom < Tbase := by
    dsimp only [Tbase]
    linarith only [le_max_left d.bottom M]
  have hSbelow (z : PParabolic.Space n × ℝ) (hz : z ∈ S) : z.2 < Tbase := by
    have hzM := hM (mem_image_of_mem Prod.snd hz)
    dsimp only [Tbase]
    linarith only [hzM, le_max_right d.bottom M]
  have hψS (j : ℕ) : tsupport (ψ j) ⊆ S := by
    intro z hz
    exact (hh j).2.2.1 (tsupport_mul_subset_right hz)
  have hcψ (j : ℕ) : HasCompactSupport (ψ j) := by
    apply HasCompactSupport.of_support_subset_isCompact hS
    intro z hz
    exact hψS j (subset_tsupport (f := ψ j) hz)
  have hψSmooth (j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (ψ j) :=
    contDiff_const.mul (hh j).1
  have hψbounds (j : ℕ) (z : PParabolic.Space n × ℝ) : 0 ≤ ψ j z ∧ ψ j z ≤ d.height := by
    refine ⟨mul_nonneg d.height_pos.le ((hh j).2.2.2.2 z).1, ?_⟩
    exact (mul_le_mul_of_nonneg_left ((hh j).2.2.2.2 z).2 d.height_pos.le).trans_eq (mul_one _)
  have hψbase (j : ℕ) :
      tsupport (ψ j) ⊆ PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom Tbase := by
    intro z hz
    have hzS := hψS j hz
    have hzΩ := hSΩ hzS
    exact ⟨hzΩ.1,hzΩ.2,hSbelow z hzS⟩
  have hFinite (j : ℕ) (T : ℝ) (hT : d.bottom < T) :
      ∃ L : ℝ, ∃ hL : d.bottom < L,
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val,
        ∃ u : ℕ → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall d.radius) d.bottom L,
        ∃ v : ℕ → PParabolic.Space n × ℝ → ℝ,
        ∃ V : PParabolic.Space n × ℝ → ℝ,
          T < L ∧
          tsupport (ψ j) ⊆ PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom L ∧
          (∀ k, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall d.radius)
            (PParabolic.Analysis.isBounded_euclideanBall d.radius) hpE hL 0
            (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (k+1) (ψ j)) (u k)) ∧
          (∀ k, ContinuousOn (v k) (closure (PParabolic.euclideanBall d.radius) ×ˢ Icc d.bottom L) ∧
            ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime d.bottom L,
              ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall d.radius), v k (x,t.val) = u k t x) ∧
          TendstoUniformlyOn v V atTop (closure (PParabolic.euclideanBall d.radius) ×ˢ Icc d.bottom L) ∧
          ContinuousOn V (closure (PParabolic.euclideanBall d.radius) ×ˢ Ici d.bottom) ∧
          PParabolic.IsWeakSupersolution p Ω V ∧
          (∀ z ∈ Ω, 0 ≤ V z ∧ V z ≤ d.height ∧ ψ j z ≤ V z) ∧
          (∀ z ∈ Ω, (V z : EReal) =
            PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (ψ j) z) ∧
          (∀ z ∈ PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom L,
            (V z : EReal) = PParabolic.Supersolutions.Comparison.pointwiseReduction p
              (PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom L) (ψ j) z) ∧
          (∀ z ∈ Ω, V z = U j z) := by
    let L : ℝ := max T Tbase + 1
    have hL : d.bottom < L := by
      dsimp only [L]
      linarith only [le_max_left T Tbase, hT]
    have hTL : T < L := by
      dsimp only [L]
      linarith only [le_max_left T Tbase]
    have hbaseL : Tbase ≤ L := by
      dsimp only [L]
      linarith only [le_max_right T Tbase]
    have hψL : tsupport (ψ j) ⊆ PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom L := by
      intro z hz
      have hz0 := hψbase j hz
      exact ⟨hz0.1,hz0.2.1, hz0.2.2.trans_le hbaseL⟩
    obtain ⟨hpE,u,v,V,hsol,hrep,hlim,hVcont,hVweak,hVbounds,hVred,hVfinite⟩ :=
      PParabolic.Obstacle.Internal.Comparison.smooth_continuation_obstacle_penalized_limit_source hn p hp
        d.radius d.bottom L d.height d.radius_pos hL d.height_pos.le
        (ψ j) (hψSmooth j) (hcψ j) hψL (hψbounds j)
    have hVU : ∀ z ∈ Ω, V z = U j z := by
      intro z hz
      apply EReal.coe_injective
      calc
        (V z : EReal) = PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (ψ j) z := hVred z hz
        _ = (U j z : EReal) := (hdata j).2.2.2.2.2 z hz
    refine ⟨L,hL,hpE,u,v,V,hTL,hψL,hsol,hrep,hlim,hVcont,hVweak,
      hVbounds,hVred,hVfinite,hVU⟩
  choose L hL hpE u v V hTL hψL hsol hrep hlim hVcont hVweak hVbounds
    hVred hVfinite hVU using hFinite
  have hUcompat :
      ∀ j T1 T2 (hT1 : d.bottom < T1) (hT2 : d.bottom < T2) k,
        (∀ (h12 : L j T1 hT1 ≤ L j T2 hT2),
          ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime d.bottom (L j T1 hT1),
            u j T1 hT1 k t =
              u j T2 hT2 k
                (PParabolic.Existence.Internal.Evolution.horizonClosedTimeInclusion (b := d.bottom)
                  (T₁ := L j T1 hT1) (T₂ := L j T2 hT2) h12 t)) ∧
        (∀ (h21 : L j T2 hT2 ≤ L j T1 hT1),
          ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime d.bottom (L j T2 hT2),
            u j T1 hT1 k
              (PParabolic.Existence.Internal.Evolution.horizonClosedTimeInclusion (b := d.bottom)
                (T₁ := L j T2 hT2) (T₂ := L j T1 hT1) h21 t) =
              u j T2 hT2 k t) := by
    intro j T1 T2 hT1 hT2 k
    constructor
    · intro h12
      let g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time d.bottom (L j T2 hT2) → ℝ → ℝ :=
        fun x t s => PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (k+1) (ψ j) x t s
      have hg := PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction
        (D := PParabolic.euclideanBall d.radius) (b := d.bottom) (T := L j T2 hT2)
        (k+1) d.height d.height_pos.le (ψ j) (hψSmooth j).continuous (hψbounds j)
      have hfunShort :
          (fun x t s => g x (PParabolic.Existence.Evolution.horizonTimeInclusion (b := d.bottom)
            (T₁ := L j T1 hT1) (T₂ := L j T2 hT2) h12 t) s) =
            PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (k+1) (ψ j) := by
        funext x t s
        simp [g, PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty,
          PParabolic.Existence.Evolution.horizonTimeInclusion]
      have hshort : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall d.radius)
          (PParabolic.Analysis.isBounded_euclideanBall d.radius) (hpE j T1 hT1) (hL j T1 hT1) 0
          (fun x t s => g x (PParabolic.Existence.Evolution.horizonTimeInclusion (b := d.bottom)
            (T₁ := L j T1 hT1) (T₂ := L j T2 hT2) h12 t) s) (u j T1 hT1 k) := by
        rw [hfunShort]
        exact hsol j T1 hT1 k
      have hlong : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall d.radius)
          (PParabolic.Analysis.isBounded_euclideanBall d.radius) (hpE j T2 hT2) (hL j T2 hT2) 0
          g (u j T2 hT2 k) := by
        change PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall d.radius)
          (PParabolic.Analysis.isBounded_euclideanBall d.radius) (hpE j T2 hT2) (hL j T2 hT2) 0
          (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (k+1) (ψ j)) (u j T2 hT2 k)
        exact hsol j T2 hT2 k
      have hcompatible :=
        PParabolic.Existence.Internal.Evolution.HorizonCompatibilityProvider.reaction_evolution_horizon_compatible
          n hn p (hpE j T1 hT1) (PParabolic.euclideanBall d.radius)
          (PParabolic.Analysis.isOpen_euclideanBall d.radius) (PParabolic.Analysis.isBounded_euclideanBall d.radius)
          (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall
            d.radius_pos)
          d.bottom (L j T1 hT1) (L j T2 hT2) (hL j T1 hT1) h12
          (((k+1 : ℕ) : ℝ) * d.height) g hg 0
          (u j T1 hT1 k) (u j T2 hT2 k) hshort hlong
      intro t
      exact hcompatible t
    · intro h21 t
      let g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time d.bottom (L j T1 hT1) → ℝ → ℝ :=
        fun x τ s => PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (k+1) (ψ j) x τ s
      have hg := PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction
        (D := PParabolic.euclideanBall d.radius) (b := d.bottom) (T := L j T1 hT1)
        (k+1) d.height d.height_pos.le (ψ j) (hψSmooth j).continuous (hψbounds j)
      have hfunShort :
          (fun x τ s => g x (PParabolic.Existence.Evolution.horizonTimeInclusion (b := d.bottom)
            (T₁ := L j T2 hT2) (T₂ := L j T1 hT1) h21 τ) s) =
            PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (k+1) (ψ j) := by
        funext x τ s
        simp [g, PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty,
          PParabolic.Existence.Evolution.horizonTimeInclusion]
      have hshort : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall d.radius)
          (PParabolic.Analysis.isBounded_euclideanBall d.radius) (hpE j T2 hT2) (hL j T2 hT2) 0
          (fun x τ s => g x (PParabolic.Existence.Evolution.horizonTimeInclusion (b := d.bottom)
            (T₁ := L j T2 hT2) (T₂ := L j T1 hT1) h21 τ) s) (u j T2 hT2 k) := by
        rw [hfunShort]
        exact hsol j T2 hT2 k
      have hlong : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall d.radius)
          (PParabolic.Analysis.isBounded_euclideanBall d.radius) (hpE j T1 hT1) (hL j T1 hT1) 0
          g (u j T1 hT1 k) := by
        change PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall d.radius)
          (PParabolic.Analysis.isBounded_euclideanBall d.radius) (hpE j T1 hT1) (hL j T1 hT1) 0
          (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (k+1) (ψ j)) (u j T1 hT1 k)
        exact hsol j T1 hT1 k
      have hcompatible :=
        PParabolic.Existence.Internal.Evolution.HorizonCompatibilityProvider.reaction_evolution_horizon_compatible
          n hn p (hpE j T2 hT2) (PParabolic.euclideanBall d.radius)
          (PParabolic.Analysis.isOpen_euclideanBall d.radius) (PParabolic.Analysis.isBounded_euclideanBall d.radius)
          (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall
            d.radius_pos)
          d.bottom (L j T2 hT2) (L j T1 hT1) (hL j T2 hT2) h21
          (((k+1 : ℕ) : ℝ) * d.height) g hg 0
          (u j T2 hT2 k) (u j T1 hT1 k) hshort hlong
      exact (hcompatible t).symm
  have hΩclosure : closure Ω = closure (PParabolic.euclideanBall d.radius) ×ˢ Ici d.bottom := by
    change closure (PParabolic.euclideanBall d.radius ×ˢ Ioi d.bottom) = _
    rw [closure_prod_eq, closure_Ioi]
  have hCompat : ∀ j T1 T2 (_hT1 : d.bottom < T1) (_hT2 : d.bottom < T2)
      (V1 V2 : PParabolic.Space n × ℝ → ℝ),
      ContinuousOn V1 (closure (PParabolic.euclideanBall d.radius) ×ˢ Ici d.bottom) →
      ContinuousOn V2 (closure (PParabolic.euclideanBall d.radius) ×ˢ Ici d.bottom) →
      EqOn V1 (U j) Ω → EqOn V2 (U j) Ω →
      EqOn V1 V2 (closure (PParabolic.euclideanBall d.radius) ×ˢ Icc d.bottom (min T1 T2)) := by
    intro j T1 T2 _hT1 _hT2 V1 V2 hV1cont hV2cont hV1 hV2 z hz
    have hV1' : EqOn V1 (U j) Ω := hV1
    have hV2' : EqOn V2 (U j) Ω := hV2
    have hV1closed := hV1'.of_subset_closure hV1cont (hdata j).1
      (by rw [← hΩclosure]; exact subset_closure)
      (by rw [← hΩclosure])
    have hV2closed := hV2'.of_subset_closure hV2cont (hdata j).1
      (by rw [← hΩclosure]; exact subset_closure)
      (by rw [← hΩclosure])
    have hzC : z ∈ closure (PParabolic.euclideanBall d.radius) ×ˢ Ici d.bottom :=
      ⟨hz.1,hz.2.1⟩
    exact (hV1closed hzC).trans (hV2closed hzC).symm
  refine ⟨h,S,U,hS,hSΩ,hh,hanti,hrec,hevent,hdata,hmono,hrawle,hRaw,hRawCanonical,
    hEnergy,?_,hTrace,hPtrace,hPboundary,
    ⟨⟨L,hL,hpE,u,v,V,?_,hUcompat⟩,hCompat⟩⟩
  · refine ⟨r,ε,hr,hrR,hε,hSr,hUcap,hSourceBound,?_⟩
    intro x hx t ht
    exact ⟨(hStrip x hx t ht).1,(hStrip x hx t ht).2.1,
      (hStrip x hx t ht).2.2,(hStripRaw x hx t ht).1,(hStripRaw x hx t ht).2⟩
  · intro j T hT
    exact ⟨hTL j T hT,hψL j T hT,hsol j T hT,hrep j T hT,hlim j T hT,
      hVcont j T hT,hVweak j T hT,hVbounds j T hT,hVred j T hT,
      hVfinite j T hT,hVU j T hT⟩


end Wiener.Necessity
end
