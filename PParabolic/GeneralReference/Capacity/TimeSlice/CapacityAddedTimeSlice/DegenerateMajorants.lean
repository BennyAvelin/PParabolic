/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.Capacity.TimeSlice.CapacityAddedTimeSlice.EarlierLargerSlice
import PParabolic.Analysis.Geometry.EuclideanBall
import PParabolic.Regularity.Degenerate.Plateau.ExistsPlateauPersistence.Proof
import PParabolic.Supersolutions.API.EssentialLowerLimitIdentification

/-! Proof-specific degenerate majorants for capacity added-time slices. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace PParabolic.Internal.TierC.CapacityAddedTimeSlice


/-- Every translated half-radius ball centered in the old closed ball lies in
the enlarged closed ball used by 
(arXiv:2610.26466v1, `lem:capacity-time-slice`). -/
private theorem degenerate_inner_ball_subset {n : ℕ}
    (x₀ x : Space n) (ρ ε r : ℝ) (hε : 0 < ε)
    (hx : x ∈ earlierJumpBall x₀ ρ)
    (hr : r ≤ ε / 2) :
    FunctionSpaces.quantitativePhysicalBall x r ⊆
      earlierJumpBall x₀ (ρ + ε) := by
  intro y hy
  have hxρ : dist (HilbertVec.ofVec x) (HilbertVec.ofVec x₀) ≤ ρ := by
    rcases hx with ⟨z, hz, rfl⟩
    simpa using (Metric.mem_closedBall.mp hz)
  have hyx : dist (HilbertVec.ofVec y) (HilbertVec.ofVec x) < r := by
    rw [PParabolic.Analysis.dist_ofVec_eq_spatialLength]
    exact hy
  have hy₀ : dist (HilbertVec.ofVec y) (HilbertVec.ofVec x₀) ≤ ρ + ε := by
    have htriangle := dist_triangle (HilbertVec.ofVec y) (HilbertVec.ofVec x)
      (HilbertVec.ofVec x₀)
    have hrε : r < ε := lt_of_le_of_lt hr
      (div_lt_self hε (by norm_num : 1 < (2 : ℝ)))
    linarith
  exact ⟨HilbertVec.ofVec y, Metric.mem_closedBall.mpr hy₀, by simp⟩

/-- For `p>2`, one persistence constant works for all source data. After a
smaller earlier paste, the same raised value reaches height `a` on the old
ball and majorizes the added slice obstacle. This proves
 from (arXiv:2610.26466v1, `lem:capacity-time-slice`) and

-/
theorem degenerate_majorants {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp2 : 2 < p.val) :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ (hp : IsWienerExponent n p)
        (D : GeneralReference.ReferenceDomain n) (b T a : ℝ),
        b < T → 0 < a →
        ∀ (ψ : GeneralReference.ObstacleDatum D b),
          Continuous ψ.function → (∀ z, ψ.function z ≤ a) →
          (∀ z ∈ tsupport ψ.function, z.2 < T) →
          ∀ (x₀ : Space n) (ρ : ℝ),
            earlierJumpBall x₀ ρ ⊆ D.carrier →
            let F : Set (Space n) := earlierJumpBall x₀ ρ
            let S : Set (Space n × ℝ) := F ×ˢ ({T} : Set ℝ)
            ∃ ε₀ : ℝ, 0 < ε₀ ∧
              ∀ ε : ℝ, 0 < ε → ε < ε₀ →
                IsCompact (earlierJumpBall x₀ (ρ + ε)) ∧
                earlierJumpBall x₀ (ρ + ε) ⊆ D.carrier ∧
                ∃ τ : ℝ, 0 < τ ∧ τ < ε ∧
                  τ < κ * a ^ (2 - p.val) * (ε / 2) ^ p.val ∧
                  ∃ d : EarlierLargerJumpData hn p hp D b T a ψ x₀ ρ ε τ,
                    (∀ x ∈ F, d.value (x, T) = a) ∧
                    ∀ z ∈ GeneralReference.continuation D b,
                      max (ψ.function z)
                        (a * Set.indicator S (fun _ : Space n × ℝ => (1 : ℝ)) z) ≤
                          d.value z := by
  obtain ⟨κ, hκ, hpersist, _hpersistComparison⟩ :=
    PParabolic.Internal.TierB.exists_plateau_persistence hn p hp2
  refine ⟨κ, hκ, ?_⟩
  intro hp D b T a hbT ha ψ hψcont hψa hψT x₀ ρ hF
  let F : Set (Space n) := earlierJumpBall x₀ ρ
  let S : Set (Space n × ℝ) := F ×ˢ ({T} : Set ℝ)
  obtain ⟨ε₀, hε₀, hsmall⟩ :=
    earlier_larger_jump hn p hp D b T a hbT ha.le ψ hψcont hψa hψT x₀ ρ hF
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hεε₀
  obtain ⟨hcompact, hFε, hchoose⟩ := hsmall ε hε hεε₀
  let η : ℝ := κ * a ^ (2 - p.val) * (ε / 2) ^ p.val
  have hη : 0 < η := by
    dsimp [η]
    positivity
  obtain ⟨τ, hτ, hτη, hτε, hτbottom, _hψshift, hdata⟩ := hchoose η hη
  let d : EarlierLargerJumpData hn p hp D b T a ψ x₀ ρ ε τ := Classical.choice hdata
  have hτpersistence : τ < κ * a ^ (2 - p.val) * (ε / 2) ^ p.val := by
    exact hτη
  have hplateau : ∀ x ∈ F, d.value (x, T) = a := by
    intro x hx
    let R : ℝ := ε / 2
    let Q : Set (Space n × ℝ) :=
      FunctionSpaces.quantitativePhysicalBall x R ×ˢ Ioo (T - τ) T
    let Qsmall : Set (Space n × ℝ) :=
      FunctionSpaces.quantitativePhysicalBall x (R / 2) ×ˢ Ioo (T - τ / 2) T
    let U : Set (Space n × ℝ) := D.carrier ×ˢ Ioi b
    have hR : 0 < R := by dsimp [R]; positivity
    have hballε : FunctionSpaces.quantitativePhysicalBall x R ⊆
        earlierJumpBall x₀ (ρ + ε) := by
      exact degenerate_inner_ball_subset x₀ x ρ ε R hε hx (by dsimp [R]; rfl)
    have hτs : b < T - τ := by linarith
    have hsT : T - τ < T := by linarith [hτ]
    have hQsubset : Q ⊆ U := by
      rintro z ⟨hzx, hzt⟩
      refine ⟨hFε (hballε hzx), ?_⟩
      exact hτs.trans hzt.1
    have hQopen : IsOpen Q := by
      dsimp [Q]
      exact (FunctionSpaces.Internal.isOpen_quantitativePhysicalBall x R).prod isOpen_Ioo
    have hQsuper : IsSuperparabolic p Q (fun z => (d.value z : EReal)) := by
      rcases d.superparabolic with ⟨hlsc, hnebot, _hfinite, hcompare⟩
      refine ⟨hlsc.mono hQsubset, (fun z hz => hnebot z (hQsubset hz)), ?_, ?_⟩
      · intro z hz
        apply subset_closure
        exact ⟨hz, EReal.coe_ne_top _⟩
      · intro lo hi s t hlohi hst hbox g hgcont hgpar hgbound z hz
        exact hcompare lo hi s t hlohi hst (hbox.trans hQsubset) g hgcont hgpar hgbound z hz
    have hQloc : ∀ z ∈ Q, ∃ V : Set (Space n × ℝ), V ∈ 𝓝 z ∧
        ∃ M : ℝ, ∀ y ∈ V ∩ Q, |d.value y| ≤ M := by
      intro z hz
      refine ⟨univ, univ_mem, a, ?_⟩
      intro y hy
      have hyU : y ∈ U := hQsubset hy.2
      have hbounds := d.bounds y hyU
      exact abs_le.mpr ⟨(neg_nonpos.mpr ha.le).trans hbounds.1, hbounds.2⟩
    have hcanonical :=
      PParabolic.IsSuperparabolic.eq_essLiminf hn p hp Q hQopen d.value hQsuper hQloc
    have hweakPersistence := hpersist x R a (T - τ) T hR ha hsT
      d.value (d.local_weak x hx) ⟨a, d.local_bounds x hx⟩ (d.local_trace x hx)
    have hsmallLower : ∀ z ∈ Qsmall, a ≤ d.value z := by
      intro z hz
      have hzspace : spatialLength (z.1 - x) < R / 2 := by
        have hzspace := hz.1
        change spatialLength (z.1 - x) < R / 2 at hzspace
        exact hzspace
      have hzQ : z ∈ Q := by
        refine ⟨?_, ⟨?_, hz.2.2⟩⟩
        · change spatialLength (z.1 - x) < R
          exact hzspace.trans (by linarith [hR])
        · linarith [hz.2.1, hτ]
      have hτR : τ < κ * a ^ (2 - p.val) * R ^ p.val := by
        simpa [R] using hτpersistence
      have htime : T < (T - τ) + κ * a ^ (2 - p.val) * R ^ p.val := by
        calc
          T = (T - τ) + τ := by ring
          _ < (T - τ) + κ * a ^ (2 - p.val) * R ^ p.val := by linarith only [hτR]
      have hztime : z.2 < (T - τ) + κ * a ^ (2 - p.val) * R ^ p.val :=
        hz.2.2.trans htime
      have hpersistz := hweakPersistence ⟨z, hzQ⟩ hzspace hztime
      have hcan := hcanonical z hzQ
      have hval : (a : EReal) ≤ (d.value z : EReal) := by
        calc
          (a : EReal) ≤ essLiminf Q d.value ⟨z, hzQ⟩ := hpersistz
          _ = (d.value z : EReal) := hcan.2.symm
      exact EReal.coe_le_coe_iff.mp hval
    have hUopen : IsOpen U := D.geometry.1.prod isOpen_Ioi
    have hxU : (x, T) ∈ U := ⟨hF hx, hbT⟩
    have hUloc : ∀ z ∈ U, ∃ V : Set (Space n × ℝ), V ∈ 𝓝 z ∧
        ∃ M : ℝ, ∀ y ∈ V ∩ U, |d.value y| ≤ M := by
      intro z hz
      refine ⟨univ, univ_mem, a, ?_⟩
      intro y hy
      have hbounds := d.bounds y hy.2
      exact abs_le.mpr ⟨(neg_nonpos.mpr ha.le).trans hbounds.1, hbounds.2⟩
    have hcanonicalGlobal :=
      PParabolic.IsSuperparabolic.eq_essLiminf hn p hp U hUopen d.value d.superparabolic hUloc
        (x, T) hxU
    let V : Set (Space n × ℝ) :=
      FunctionSpaces.quantitativePhysicalBall x (R / 2) ×ˢ Ioo (T - τ / 2) (T + τ / 2)
    have hVopen : IsOpen V := by
      dsimp [V]
      exact (FunctionSpaces.Internal.isOpen_quantitativePhysicalBall x (R / 2)).prod isOpen_Ioo
    have hxV : (x, T) ∈ V := by
      refine ⟨?_, ?_⟩
      · change spatialLength (x - x) < R / 2
        have hhalf : 0 < R / 2 := by positivity
        simpa only [sub_self, Analysis.spatialLength_eq_norm, HilbertVec.ofVec,
          WithLp.toLp_zero, norm_zero] using hhalf
      · constructor <;> linarith [hτ]
    have hVnhds : V ∈ 𝓝 (x, T) := hVopen.mem_nhds hxV
    have hVpastMeasurable : MeasurableSet
        (V ∩ {y : Space n × ℝ | y.2 < T}) :=
      hVopen.measurableSet.inter (isOpen_lt continuous_snd continuous_const).measurableSet
    have hpastAE : ∀ᵐ y ∂(volume.restrict U).restrict
        (V ∩ {y : Space n × ℝ | y.2 < T}),
        (a : EReal) ≤ (d.value y : EReal) := by
      filter_upwards [ae_restrict_mem hVpastMeasurable] with y hy
      have hySmall : y ∈ Qsmall := by
        exact ⟨hy.1.1, ⟨hy.1.2.1, hy.2⟩⟩
      exact EReal.coe_le_coe_iff.mpr (hsmallLower y hySmall)
    have hpast : (a : EReal) ≤ pastEssLiminf U d.value ⟨(x, T), hxU⟩ := by
      unfold PParabolic.pastEssLiminf
      apply le_iSup_of_le V
      apply le_iSup_of_le hVnhds
      exact le_essInf_of_ae_le _ hpastAE
    have hvalueLower : a ≤ d.value (x, T) := by
      apply EReal.coe_le_coe_iff.mp
      rw [hcanonicalGlobal.1]
      exact hpast
    exact le_antisymm (d.bounds (x, T) hxU).2 hvalueLower
  refine ⟨hcompact, hFε, τ, hτ, hτε, hτpersistence, d, hplateau, ?_⟩
  intro z hz
  change z ∈ D.carrier ×ˢ Ioi b at hz
  have hψ : ψ.function z ≤ d.value z := d.obstacle_le_value z hz
  have hslice : a * Set.indicator S (fun _ : Space n × ℝ => (1 : ℝ)) z ≤ d.value z := by
    by_cases hzS : z ∈ S
    · have hzS' : z.1 ∈ F ∧ z.2 = T := by simpa [S] using hzS
      have hindicator : Set.indicator S (fun _ : Space n × ℝ => (1 : ℝ)) z = 1 :=
        Set.indicator_of_mem hzS _
      have hzEq : z = (z.1, T) := Prod.ext rfl hzS'.2
      rw [hindicator, hzEq, hplateau z.1 hzS'.1]
      simp
    · have hindicator : Set.indicator S (fun _ : Space n × ℝ => (1 : ℝ)) z = 0 :=
        Set.indicator_of_notMem hzS _
      rw [hindicator, mul_zero]
      exact (d.bounds z hz).1
  exact max_le hψ hslice


end PParabolic.Internal.TierC.CapacityAddedTimeSlice
