/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialClosure
public import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialTraceBudget
import PParabolic.FunctionSpaces.TimeDependent.BochnerDirichlet
import PParabolic.FunctionSpaces.TimeDependent.ProductLpFubini
import PParabolic.FunctionSpaces.TimeDependent.JointRepresentatives
import PParabolic.Obstacle.Penalty.SpatialTranslation
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set MeasureTheory Filter Wiener Wiener.LocalEnergy.Weak Wiener.Evolution
open scoped Topology ENNReal ContDiff
theorem _root_.PParabolic.Capacity.Internal.Necessity.compactPotential_cutoff_family_with_raw_limit {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) :
    ∃ (h : ℕ → PParabolic.Space n × ℝ → ℝ) (S : Set (PParabolic.Space n × ℝ))
      (U : ℕ → PParabolic.Space n × ℝ → ℝ),
      IsCompact S ∧ S ⊆ PParabolic.Capacity.continuation d ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (h j) ∧ HasCompactSupport (h j) ∧
        tsupport (h j) ⊆ S ∧
        d.compactSet ⊆ interior {z | h j z = 1} ∧
        ∀ z, 0 ≤ h j z ∧ h j z ≤ 1) ∧
      (∀ z, Antitone (fun j => h j z)) ∧
      (∀ O : Set (PParabolic.Space n × ℝ), IsOpen O → d.compactSet ⊆ O →
        ∀ᶠ j in atTop, tsupport (h j) ⊆ O) ∧
      (∀ j, ContinuousOn (U j)
          (closure (PParabolic.euclideanBall d.radius) ×ˢ Ici d.bottom) ∧
        PParabolic.IsWeakSupersolution p (PParabolic.Capacity.continuation d) (U j) ∧
        (∀ z ∈ PParabolic.Capacity.continuation d,
          0 ≤ U j z ∧ U j z ≤ d.height ∧
            d.height * h j z ≤ U j z) ∧
        PParabolic.IsSuperparabolic p (PParabolic.Capacity.continuation d)
          (fun z => (U j z : EReal)) ∧
        (∀ v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p (PParabolic.Capacity.continuation d)
            (fun z => d.height * h j z),
          ∀ z ∈ PParabolic.Capacity.continuation d, (U j z : EReal) ≤ v z) ∧
        (∀ z ∈ PParabolic.Capacity.continuation d,
          PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Capacity.continuation d)
            (fun z => d.height * h j z) z = (U j z : EReal)) ∧
        PParabolic.IsWeakSolution p
          (PParabolic.Capacity.continuation d \ tsupport (fun z => d.height * h j z)) (U j) ∧
        (∀ T : ℝ, d.bottom < T →
          ∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall d.radius),
            MemLp w p.q (volume.restrict (Ioo d.bottom T)) ∧
            ∀ᵐ t ∂volume.restrict (Ioo d.bottom T),
              ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict (PParabolic.euclideanBall d.radius)]
                fun x => U j (x,t)) ∧
        (∃ ε : ℝ, 0 < ε ∧
          ∀ x ∈ PParabolic.euclideanBall d.radius, ∀ t ∈ Ioo d.bottom (d.bottom + ε),
            U j (x,t) = 0) ∧
        (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ x ∈ PParabolic.euclideanBall d.radius,
            d.radius - δ < PParabolic.spatialLength x →
              ∀ t : ℝ, d.bottom < t → |U j (x,t)| < ε)) ∧
      (∀ j z, z ∈ PParabolic.Capacity.continuation d → U (j+1) z ≤ U j z) ∧
      (∀ j z, z ∈ PParabolic.Capacity.continuation d →
        PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z ≤
          (U j z : EReal)) ∧
      (∀ z ∈ PParabolic.Capacity.continuation d,
        (⨅ j, (U j z : EReal)) = PParabolic.Supersolutions.Comparison.pointwiseReduction p
          (PParabolic.Capacity.continuation d) (PParabolic.Capacity.obstacle d) z) ∧
      (∀ v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p (PParabolic.Capacity.continuation d) (PParabolic.Capacity.obstacle d),
        ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ z ∈ PParabolic.Capacity.continuation d,
          (U j z : EReal) ≤ v z + (ε : EReal)) := by
  classical
  obtain ⟨h,S,U,hS,hSΩ,hh,hanti,hevent,hUdata,hmono,hBalLe⟩ :=
    PParabolic.Capacity.Internal.Necessity.compactPotential_smooth_cutoff_family hn p hp d
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Capacity.continuation d
  let ψ : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z => d.height * h j z
  have hΩ : IsOpen Ω := by
    change IsOpen (PParabolic.euclideanBall d.radius ×ˢ Ioi d.bottom)
    exact (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi
  have hKΩ : d.compactSet ⊆ Ω := by
    intro z hz
    have hzQ := d.subset hz
    change z.1 ∈ PParabolic.euclideanBall d.radius ∧ z.2 ∈ Ioo d.bottom d.top at hzQ
    change z.1 ∈ PParabolic.euclideanBall d.radius ∧ d.bottom < z.2
    exact ⟨hzQ.1,hzQ.2.1⟩
  have hUsp (j : ℕ) := (hUdata j).2.2.2.1
  have hUweak (j : ℕ) := (hUdata j).2.1
  have hUoff (j : ℕ) := (hUdata j).2.2.2.2.2.2.1
  have hUleast (j : ℕ) := (hUdata j).2.2.2.2.1
  have hUrange (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) := (hUdata j).2.2.1 z hz
  have hMajor (j : ℕ) :
      (fun z => (U j z : EReal)) ∈
        PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω (PParabolic.Capacity.obstacle d) := by
    refine ⟨hUsp j, ?_⟩
    intro z hz
    have hcut : PParabolic.Capacity.obstacle d z ≤ d.height * h j z := by
      by_cases hK : z ∈ d.compactSet
      · have hOne : h j z = 1 := by
          have hm := interior_subset ((hh j).2.2.2.1 hK)
          simpa only [Set.mem_ofPred_eq] using hm
        simp [PParabolic.Capacity.obstacle, hK, hOne]
      · simp [PParabolic.Capacity.obstacle, hK]
        exact mul_nonneg d.height_pos.le ((hh j).2.2.2.2 z).1
    refine ⟨EReal.coe_le_coe_iff.mpr (hUrange j z hz).1, ?_⟩
    exact EReal.coe_le_coe_iff.mpr (hcut.trans (hUrange j z hz).2.2)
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
  have hEventually (v : PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω (PParabolic.Capacity.obstacle d))
      (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ j in atTop, ∀ z ∈ Ω, (U j z : EReal) ≤ v.val z + (ε : EReal) := by
    let O : Set (PParabolic.Space n × ℝ) := Ω ∩ {y | (d.height - ε : EReal) < v.val y}
    have hLower : ∀ y, y ∈ O → (d.height - ε : EReal) < v.val y := fun y hy => hy.2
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
    obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (hevent O hOopen hKO)
    refine Filter.eventually_atTop.2 ⟨N,?_⟩
    intro j hNj
    have hSupport : tsupport (ψ j) ⊆ O := by
      intro y hy
      exact hN j hNj (tsupport_mul_subset_right hy)
    intro z hz
    exact hUleast j _ (hShiftMajor v ε hε O j hSupport hLower) z hz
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
  have hRawLe (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (PParabolic.Capacity.obstacle d) z ≤
        ⨅ j, (U j z : EReal) := by
    apply le_iInf
    intro j
    exact iInf_le_of_le ⟨fun y => (U j y : EReal), hMajor j⟩ le_rfl
  have hRawGe (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      (⨅ j, (U j z : EReal)) ≤
        PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (PParabolic.Capacity.obstacle d) z := by
    change (⨅ j, (U j z : EReal)) ≤
      ⨅ v : PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω (PParabolic.Capacity.obstacle d), v.val z
    apply le_iInf
    intro v
    exact hLimitLe v z hz
  exact ⟨h,S,U,hS,hSΩ,hh,hanti,hevent,hUdata,hmono,hBalLe,
    (fun z hz => le_antisymm (hRawGe z hz) (hRawLe z hz)),
    fun v hv ε hε => hEventually ⟨v,hv⟩ ε hε⟩

private theorem zero_trace_of_uniform_energy_and_value_limit {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (b T : ℝ) (z : ℕ → PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p hD hb)
    (hz : ∀ j, MemLp (z j) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (B : ℝ) (hbudget : ∀ j, (∫ t, ‖z j t‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ B)
    (F : ℕ → PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (A : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (hF : ∀ j, MemLp (F j) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hA : MemLp A p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hconv : Tendsto (fun j => eLpNorm (F j-A) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
      atTop (𝓝 0))
    (hrep : ∀ j, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (z j t).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => F j (x,t))
    (V : PParabolic.Space n × ℝ → ℝ) (hAvalue : ∀ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
      A y = V (y.1,y.2.val)) :
    ∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p hD,
      MemLp w p.q (volume.restrict (Ioo b T)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo b T),
        ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] fun x => V (x,t)) ∧
      (∫ t, ‖(w t).val.snd‖ ^ p.val ∂volume.restrict (Ioo b T)) ≤ B := by
  classical
  have hB := hbudget
  have hB0 : 0 ≤ B := (integral_nonneg fun t =>
    Real.rpow_nonneg (norm_nonneg (z 0 t)) _).trans (hB 0)
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := inferInstanceAs
    (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
  have hconvLp : Tendsto (fun j => (hF j).toLp (F j)) atTop (𝓝 (hA.toLp A)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' F hF A hA).mpr hconv
  let : NeZero n := ⟨by omega⟩
  obtain ⟨C,_hC,hCbound⟩ := PParabolic.FunctionSpaces.ZeroTraceClass.exists_value_poincare_constant p hD hb
  let S : PParabolic.FunctionSpaces.DirichletSpace hn p hD hb →L[ℝ] Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D) :=
    PParabolic.FunctionSpaces.DirichletSpace.scalarLpLinear.mkContinuous C (fun q => hCbound q.toClass)
  let J : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p hD hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) →L[ℝ]
      Lp (Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    S.compLpL p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
  obtain ⟨e,he,_heInv⟩ := PParabolic.FunctionSpaces.Internal.Evolution.exists_spaceTimeLp_equiv_iteratedLp hb b T (E := ℝ) p
  have hJ (j) : J ((hz j).toLp (z j)) = e ((hF j).toLp (F j)) := by
    apply Lp.ext
    filter_upwards [S.coeFn_compLpL ((hz j).toLp (z j)), (hz j).coeFn_toLp,
      he ((hF j).toLp (F j)),
      PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_spatial_sections (hF j).coeFn_toLp,hrep j]
      with t ht hzj heF hFs hs
    change (S.compLpL p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ((hz j).toLp (z j))) t = _
    rw [ht,hzj]
    apply Lp.ext
    exact hs.trans (heF.trans hFs).symm
  obtain ⟨W,σ,hσ,hW⟩ := PParabolic.FunctionSpaces.Internal.Evolution.exists_timeDirichlet_weak_subsequence_of_integral_bound b T z hz ⟨B,hB⟩
  have hWnorm : ‖W‖ ≤ B ^ p.val⁻¹ := by
    apply NormedSpace.norm_le_dual_bound (𝕜 := ℝ) W (Real.rpow_nonneg hB0 _)
    intro L
    apply le_of_tendsto (hW L).norm
    apply Eventually.of_forall
    intro j
    calc
      ‖L ((hz (σ j)).toLp (z (σ j)))‖ ≤
          ‖L‖ * ‖(hz (σ j)).toLp (z (σ j))‖ := L.le_opNorm _
      _ ≤ ‖L‖ * (B ^ p.val⁻¹) := mul_le_mul_of_nonneg_left
        (PParabolic.FunctionSpaces.Internal.Evolution.norm_toLp_timeDirichlet_le_of_integral_bound b T (z (σ j)) (hz (σ j)) B (hB (σ j)))
        (norm_nonneg _)
      _ = B ^ p.val⁻¹ * ‖L‖ := mul_comm _ _
  have hWenergy : (∫ t, ‖W t‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ B := by
    rw [← PParabolic.Analysis.Internal.lp_norm_rpow_integral p]
    calc
      _ ≤ (B ^ p.val⁻¹) ^ p.val := Real.rpow_le_rpow (norm_nonneg _) hWnorm p.pos.le
      _ = B := Real.rpow_inv_rpow hB0 p.pos.ne'
  have hJW : J W = e (hA.toLp A) := by
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr
    intro L
    have hw := hW (L.comp J)
    have hstrong := (L.continuous.tendsto (e (hA.toLp A))).comp
      (((e.continuous.tendsto (hA.toLp A)).comp hconvLp).comp hσ.tendsto_atTop)
    change Tendsto (fun j => L (J ((hz (σ j)).toLp (z (σ j))))) atTop (𝓝 (L (J W))) at hw
    simp only [hJ] at hw
    exact tendsto_nhds_unique hw hstrong
  have hsect : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (W t).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => V (x,t.val) := by
    have hS := S.coeFn_compLpL W
    change ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, J W t = S (W t) at hS
    rw [hJW] at hS
    filter_upwards [hS,he (hA.toLp A),PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_spatial_sections hA.coeFn_toLp]
      with t ht heA hAt
    rw [ht] at heA
    exact (heA.trans hAt).trans (Eventually.of_forall fun x => hAvalue (x,t))
  let E := PParabolic.FunctionSpaces.DirichletSpace.classContinuousLinearEquiv (hn := hn) (p := p) (ho := hD) (hb := hb)
  let wT : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.ZeroTraceClass p hD := fun t => E (W t)
  have hwT : MemLp wT p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := E.toContinuousLinearMap.comp_memLp' (Lp.memLp W)
  let w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p hD := Function.extend (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) wT (fun _ => 0)
  have hwe (t : PParabolic.FunctionSpaces.Evolution.Time b T) : w t.val = wT t := Subtype.val_injective.extend_apply _ _ t
  have hwm : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => w t.val) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    (memLp_congr_ae (Eventually.of_forall hwe)).mpr hwT
  have htraceEnergy : (∫ t, ‖(w t).val.snd‖ ^ p.val ∂volume.restrict (Ioo b T)) ≤ B := by
    rw [← PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp (fun t => ‖(w t).val.snd‖ ^ p.val)]
    calc
      _ = ∫ t, ‖W t‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
        apply integral_congr_ae
        filter_upwards [] with t
        rw [hwe t]
        change ‖(W t).gradientLp‖ ^ p.val = ‖W t‖ ^ p.val
        rw [PParabolic.FunctionSpaces.DirichletSpace.norm_eq_gradient]
      _ ≤ B := hWenergy
  refine ⟨w,PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mp hwm,?_,htraceEnergy⟩
  apply PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp
  filter_upwards [hsect] with t ht
  rw [hwe t]
  exact ht


/-- The exact canonical compact potential has zero lateral Sobolev trace on
 every finite continuation horizon. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.compactPotential_zero_lateral_sobolev_trace {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) :
    ∀ T : ℝ, d.bottom < T →
      ∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall (n := n) d.radius),
        MemLp w p.q (volume.restrict (Ioo d.bottom T)) ∧
        ∀ᵐ t ∂volume.restrict (Ioo d.bottom T),
          ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall d.radius)]
            fun x => (PParabolic.balayage p d.radius d.bottom
              (PParabolic.Capacity.obstacle d) (x,t)).toReal := by
  classical
  obtain ⟨h,S,U,hS,hSΩ,hh,hanti,hevent,hdata,hmono,hBalLe,hraw,_hmajorants⟩ :=
    PParabolic.Capacity.Internal.Necessity.compactPotential_cutoff_family_with_raw_limit hn p hp d
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Capacity.continuation d
  let PE : PParabolic.Space n × ℝ → EReal :=
    PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d)
  let P : PParabolic.Space n × ℝ → ℝ := fun z => (PE z).toReal
  have hΩ : IsOpen Ω := by
    change IsOpen (PParabolic.euclideanBall d.radius ×ˢ Ioi d.bottom)
    exact (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi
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
  intro T hbT
  obtain ⟨c,hc⟩ := (hS.image continuous_snd).bddAbove
  let H : ℝ := max (max T d.bottom) c + 1
  have hTH : T < H := by
    dsimp [H]
    linarith only [le_max_left T d.bottom,le_max_left (max T d.bottom) c]
  have hbH : d.bottom < H := hbT.trans hTH
  have hSQ : S ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall d.radius) d.bottom H := by
    intro z hz
    have hzΩ := hSΩ hz
    have hzc : z.2 ≤ c := hc ⟨z,hz,rfl⟩
    refine ⟨hzΩ.1,hzΩ.2,?_⟩
    dsimp [H]
    linarith only [hzc,le_max_right (max T d.bottom) c]
  obtain ⟨B,hB,hbudget⟩ := PParabolic.Capacity.Internal.Comparison.smooth_continuation_obstacle_common_trace_budget
    hn p hp d.radius d.bottom H d.height d.radius_pos hbH d.height_pos.le S hS hSQ
  have hψ (j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (fun z => d.height*h j z) :=
    contDiff_const.mul (hh j).1
  have hψS (j : ℕ) : tsupport (fun z => d.height*h j z) ⊆ S :=
    fun z hz => (hh j).2.2.1 (tsupport_mul_subset_right hz)
  have hψcompact (j : ℕ) : HasCompactSupport (fun z => d.height*h j z) := by
    apply HasCompactSupport.of_support_subset_isCompact hS
    intro z hz
    exact hψS j (subset_tsupport (f := fun z => d.height*h j z) hz)
  have hψbounds (j : ℕ) (z : PParabolic.Space n × ℝ) :
      0 ≤ d.height*h j z ∧ d.height*h j z ≤ d.height := by
    refine ⟨mul_nonneg d.height_pos.le ((hh j).2.2.2.2 z).1,?_⟩
    simpa only [mul_one] using mul_le_mul_of_nonneg_left ((hh j).2.2.2.2 z).2 d.height_pos.le
  have hprofiles (j : ℕ) : ∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall d.radius),
      MemLp w p.q (volume.restrict (Ioo d.bottom H)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo d.bottom H),
        ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall d.radius)]
          fun x => U j (x,t)) ∧
      (∫ t, ‖(w t).val.snd‖ ^ p.val ∂volume.restrict (Ioo d.bottom H)) ≤ d.height*B := by
    obtain ⟨w,hwm,hwr,hwe⟩ := hbudget (fun z => d.height*h j z)
      (hψ j) (hψcompact j) (hψS j) (hψbounds j)
    refine ⟨w,hwm,?_,hwe⟩
    filter_upwards [hwr,ae_restrict_mem measurableSet_Ioo] with t ht htime
    filter_upwards [ht,ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall d.radius).measurableSet] with x hx hxD
    have hr := (hdata j).2.2.2.2.2.1 (x,t) ⟨hxD,htime.1⟩
    have he := congrArg EReal.toReal hr
    exact hx.trans (by simpa only [EReal.toReal_coe,PParabolic.Capacity.continuation] using he)
  choose wS hwmS hrepS henergyS using hprofiles
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall d.radius
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder D d.bottom H
  have hD : IsOpen D := PParabolic.Analysis.isOpen_euclideanBall d.radius
  have hDb : Bornology.IsBounded D := PParabolic.Analysis.isBounded_euclideanBall d.radius
  have hQ : IsOpen Q := hD.prod isOpen_Ioo
  have hQΩ : Q ⊆ Ω := fun z hz => ⟨hz.1,hz.2.1⟩
  let E := PParabolic.FunctionSpaces.DirichletSpace.classContinuousLinearEquiv (hn := hn) (p := p) (ho := hD) (hb := hDb)
  let Z : ℕ → PParabolic.FunctionSpaces.Evolution.Time d.bottom H → PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb := fun j t => E.symm (wS j t.val)
  let F : ℕ → PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time d.bottom H → ℝ := fun j y => U j (y.1,y.2.val)
  let A : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time d.bottom H → ℝ := fun y => P (y.1,y.2.val)
  have hZm (j : ℕ) : MemLp (Z j) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure d.bottom H) :=
    E.symm.toContinuousLinearMap.comp_memLp' ((PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff).mpr (hwmS j))
  have hZbudget (j : ℕ) : (∫ t, ‖Z j t‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure d.bottom H) ≤ d.height*B := by
    calc
      _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time d.bottom H, ‖(wS j t.val).val.snd‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure d.bottom H := by
        apply integral_congr_ae
        filter_upwards [] with t
        change ‖PParabolic.FunctionSpaces.DirichletSpace.fromClass (hn := hn) (hb := hDb) (wS j t.val)‖ ^ p.val = _
        rw [PParabolic.FunctionSpaces.DirichletSpace.norm_eq_gradient]
        rfl
      _ = ∫ t, ‖(wS j t).val.snd‖ ^ p.val ∂volume.restrict (Ioo d.bottom H) :=
        PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp (b := d.bottom) (T := H) (fun t => ‖(wS j t).val.snd‖ ^ p.val)
      _ ≤ d.height*B := henergyS j
  have hZrep (j : ℕ) : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure d.bottom H,
      (Z j t).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => F j (x,t) := by
    have he := (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff).mpr (hrepS j)
    filter_upwards [he] with t ht
    exact ht
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D d.bottom H) := inferInstanceAs
    (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure d.bottom H)))
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D d.bottom H = volume.restrict Q := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
    rfl
  have hmemD : ∀ᵐ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time d.bottom H ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D d.bottom H, y.1 ∈ D := by
    apply (Measure.ae_prod_iff_ae_ae (hD.measurableSet.preimage measurable_fst)).mpr
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    exact Eventually.of_forall fun _ => hx
  have hFm (j : ℕ) : MemLp (F j) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D d.bottom H) := by
    have hval : AEStronglyMeasurable (U j) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D d.bottom H) := by
      rw [hμ]
      exact (hweak j).1.1.mono_measure (Measure.restrict_mono hQΩ le_rfl)
    rw [← PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure D d.bottom H] at hval
    have hm := (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (n := n) d.bottom H).aestronglyMeasurable_map_iff.mp hval
    apply MemLp.of_bound hm d.height
    filter_upwards [hmemD] with y hy
    have hbnd := hrange j (y.1,y.2.val) ⟨hy,y.2.property.1⟩
    change ‖U j (y.1,y.2.val)‖ ≤ d.height
    rw [Real.norm_eq_abs,abs_of_nonneg hbnd.1]
    exact hbnd.2.1
  have hPotential := PParabolic.Capacity.Internal.Necessity.compactPotentialSource_weakRiesz hn p hp d
  have hAm : MemLp A p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D d.bottom H) := by
    have hval : AEStronglyMeasurable P (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D d.bottom H) := by
      rw [hμ]
      exact hPotential.2.1.1.1.mono_measure (Measure.restrict_mono hQΩ le_rfl)
    rw [← PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure D d.bottom H] at hval
    have hm := (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (n := n) d.bottom H).aestronglyMeasurable_map_iff.mp hval
    apply MemLp.of_bound hm d.height
    filter_upwards [hmemD] with y hy
    have hbnd := hPotential.2.2.1 ⟨(y.1,y.2.val),⟨hy,y.2.property.1⟩⟩
    change ‖P (y.1,y.2.val)‖ ≤ d.height
    rw [Real.norm_eq_abs,abs_of_nonneg hbnd.1]
    exact hbnd.2
  have hpoint : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D d.bottom H,
      Tendsto (fun j => F j y) atTop (𝓝 (A y)) := by
    have he : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D d.bottom H,
        Tendsto (fun j => U j z) atTop (𝓝 (P z)) := by
      rw [hμ]
      exact hLimitAE.filter_mono (ae_mono (Measure.restrict_mono hQΩ le_rfl))
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff (D := D) (b := d.bottom) (T := H)
      (P := fun z => Tendsto (fun j => U j z) atTop (𝓝 (P z)))).mpr he
  have hdom (j : ℕ) : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D d.bottom H, ‖F j y‖ ≤ ‖d.height‖ := by
    filter_upwards [hmemD] with y hy
    have hbnd := hrange j (y.1,y.2.val) ⟨hy,y.2.property.1⟩
    change ‖U j (y.1,y.2.val)‖ ≤ ‖d.height‖
    rw [Real.norm_eq_abs,abs_of_nonneg hbnd.1,Real.norm_eq_abs,abs_of_nonneg d.height_pos.le]
    exact hbnd.2.1
  have hconv : Tendsto (fun j => eLpNorm (F j-A) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D d.bottom H))
      atTop (𝓝 0) :=
    PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated
      (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top
      (fun j => (hFm j).aestronglyMeasurable) hAm (memLp_const d.height) hdom hpoint
  obtain ⟨w,hwm,hwrep,_henergy⟩ := Wiener.Necessity.zero_trace_of_uniform_energy_and_value_limit hn p hD hDb
    d.bottom H Z hZm (d.height*B) hZbudget F A hFm hAm hconv hZrep P (fun _ => rfl)
  have htime : Ioo d.bottom T ⊆ Ioo d.bottom H := fun t ht => ⟨ht.1,ht.2.trans hTH⟩
  have hmeasure : volume.restrict (Ioo d.bottom T) ≤ volume.restrict (Ioo d.bottom H) :=
    Measure.restrict_mono htime le_rfl
  exact ⟨w,hwm.mono_measure hmeasure,hwrep.filter_mono (ae_mono hmeasure)⟩

end Wiener.Necessity
