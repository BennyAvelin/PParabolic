/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.CompactZeroExtension
public import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialProperties
public import PParabolic.Capacity.Infrastructure.Necessity.StabilizedGlobalMeasure
import PParabolic.Capacity.MeasureTopIndependence
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Wiener
open Wiener.LocalEnergy.Degenerate Wiener.Comparison
open scoped ENNReal
namespace Wiener.Necessity

/-- A compatible family of the literal zero-extended compact potentials on
finite horizons, with the stabilizing ball chosen separately for each horizon. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.compact_pinned_potential_measure_horizon_family {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (R a b t₁ t₂ : ℝ) (hR : 0 < R) (ha : 0 < a)
    (hbt₁ : b < t₁) (ht₁t₂ : t₁ ≤ t₂)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (hKbox : K ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂) :
    ∃ (P : ℝ → PParabolic.Space n × ℝ → ℝ) (μ : Measure (PParabolic.Space n × ℝ)),
      IsFiniteMeasure μ ∧ IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧ μ Kᶜ = 0 ∧ μ K < ⊤ ∧
      (∀ T z, 0 ≤ P T z ∧ P T z ≤ a) ∧
      (∀ T z, z.2 ≤ b → P T z = 0) ∧
      (∀ T₁ T₂, T₁ ≤ T₂ → ∀ z, z.2 ≤ T₁ → P T₁ z = P T₂ z) ∧
      (∀ T, ∃ d : PParabolic.CapacityDatum n,
        d.compactSet = K ∧ d.height = a ∧ d.bottom = b ∧ T < d.top ∧
        Measure.map (Subtype.val : PParabolic.Capacity.cylinder d → PParabolic.Space n × ℝ)
          (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p.val (Or.inr p.property) d) = μ ∧
        ∀ z, P T z = if z.2 ≤ b then 0 else
          (PParabolic.euclideanBall d.radius).indicator
            (fun x => (PParabolic.balayage p.val d.radius d.bottom (PParabolic.Capacity.obstacle d) (x,z.2)).toReal) z.1) ∧
      ∀ T, ∃ R₀ : ℝ, ∀ e : PParabolic.CapacityDatum n,
        e.compactSet = K → e.height = a → e.bottom = b → R₀ ≤ e.radius → T < e.top →
        (∀ z, z.2 ≤ T →
          (z.2 ≤ b ∨ z.1 ∉ PParabolic.euclideanBall e.radius → P T z = 0) ∧
          (b < z.2 → z.1 ∈ PParabolic.euclideanBall e.radius →
            P T z = (PParabolic.balayage p.val e.radius e.bottom (PParabolic.Capacity.obstacle e) z).toReal)) ∧
        Measure.map (Subtype.val : PParabolic.Capacity.cylinder e → PParabolic.Space n × ℝ)
          (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p.val (Or.inr p.property) e) = μ := by
  classical
  let H : ℝ → ℝ := fun T => max T t₂ + 2
  let L : ℝ → ℝ := fun T => PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (R+1) a b (H T) + 4
  have hbH (T : ℝ) : b < H T := by dsimp [H]; linarith [le_max_right T t₂]
  have hHT (T : ℝ) : T < H T := by dsimp [H]; linarith [le_max_left T t₂]
  have hHt₂ (T : ℝ) : t₂ < H T := by dsimp [H]; linarith [le_max_right T t₂]
  have hRL (T : ℝ) : R < L T := by
    have h := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_lower p.val p.property (R+1) a b (H T) ha.le (hbH T).le
    dsimp [L]
    linarith
  have hLpos (T : ℝ) : 0 < L T := hR.trans (hRL T)
  let d : ℝ → PParabolic.CapacityDatum n := fun T =>
    ⟨L T,b,H T+1,a,K,hLpos T,(hbH T).trans (by linarith),ha,hK,
      by intro z hz; have h := hKbox hz; exact ⟨lt_trans h.1 (hRL T),hbt₁.trans_le h.2.1,by linarith [h.2.2,hHt₂ T]⟩⟩
  let P : ℝ → PParabolic.Space n × ℝ → ℝ := fun T z =>
    if z.2 ≤ b then 0 else (PParabolic.euclideanBall (L T)).indicator
      (fun x => (PParabolic.balayage p.val (L T) b (K.indicator (fun _ => a)) (x,z.2)).toReal) z.1
  obtain ⟨μ,hμfin,hμlocal,hμreg,hμsupport,hμK,hμmaps⟩ :=
    PParabolic.Capacity.Internal.Necessity.compact_stabilized_global_riesz_measure hn p R a b t₁ t₂ hR ha hbt₁ ht₁t₂ K hK hKbox
  refine ⟨P, μ, hμfin, hμlocal, hμreg, hμsupport, hμK, ?_, ?_, ?_, ?_, ?_⟩
  · intro T z
    by_cases ht : z.2 ≤ b
    · simp [P,ht,ha.le]
    · by_cases hx : z.1 ∈ PParabolic.euclideanBall (L T)
      · have h := (PParabolic.Capacity.Internal.Necessity.compactPotential_properties hn p.val (Or.inr p.property) (d T)).2.1 z
          ⟨hx,lt_of_not_ge ht⟩
        simpa only [P,ht,if_false,indicator_of_mem hx,d,PParabolic.Capacity.obstacle] using h
      · simp [P,ht,hx,ha.le]
  · intro T z ht
    simp [P,ht]
  · intro T₁ T₂ hTT z hzT
    by_cases ht : z.2 ≤ b
    · simp [P,ht]
    · have hbt : b < z.2 := lt_of_not_ge ht
      have hHmono : H T₁ ≤ H T₂ := by
        have hm := max_le_max hTT (le_rfl : t₂ ≤ t₂)
        dsimp [H]
        linarith
      have hLmono : L T₁ ≤ L T₂ := by
        have hm := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_mono p.val p.property (R+1) a b ha.le hHmono
        dsimp [L]
        linarith
      let τ := max T₁ t₂ + 1
      have ht₂τ : t₂ ≤ τ := by dsimp [τ]; linarith [le_max_right T₁ t₂]
      have hτH : τ + 1 = H T₁ := by dsimp [τ,H]; ring
      have hsource : K ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ τ := by
        intro y hy
        have hy' := hKbox hy
        exact ⟨hy'.1,hy'.2.1,hy'.2.2.trans ht₂τ⟩
      have ht₁τ : t₁ ≤ τ := ht₁t₂.trans ht₂τ
      have hzH : z.2 < τ + 1 := by dsimp [τ]; linarith [le_max_left T₁ t₂]
      have hthreshold : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (R+1) a b (τ+1) + 3 ≤ (d T₁).radius := by
        change PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (R+1) a b (τ+1) + 3 ≤ L T₁
        rw [hτH]
        dsimp [L]
        linarith
      by_cases hx : z.1 ∈ PParabolic.euclideanBall (L T₁)
      · have hx₂ : z.1 ∈ PParabolic.euclideanBall (L T₂) := lt_of_lt_of_le hx hLmono
        have hstab := PParabolic.Capacity.Internal.Capacity.compact_potential_zero_extension_stabilizes hn p R a b t₁ τ
          hR ha hbt₁ ht₁τ K hK hsource (d T₁) (d T₂) rfl rfl rfl rfl rfl rfl
          hthreshold hLmono (by dsimp [d]; linarith [hτH]) (by dsimp [d]; linarith [hτH,hHmono])
        have he := hstab.1 z ⟨hx,hbt,hzH⟩
        simpa only [P,ht,if_false,indicator_of_mem hx,indicator_of_mem hx₂,d,PParabolic.Capacity.obstacle]
          using congrArg EReal.toReal he
      · by_cases hx₂ : z.1 ∈ PParabolic.euclideanBall (L T₂)
        · let mid : ℝ := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (R+1) a b (τ+1) + 3
          have hmidR : R < mid := by
            have h := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_lower p.val p.property (R+1) a b (τ+1) ha.le (by linarith [hbt₁,ht₁τ])
            dsimp [mid]
            linarith
          have hmidpos : 0 < mid := hR.trans hmidR
          let dm : PParabolic.CapacityDatum n :=
            ⟨mid,b,τ+2,a,K,hmidpos,by linarith [hbt₁,ht₁τ],ha,hK,
              by intro y hy; have h := hsource hy; exact ⟨lt_trans h.1 hmidR,hbt₁.trans_le h.2.1,by linarith [h.2.2]⟩⟩
          have hmLt : mid < L T₁ := by dsimp [mid,L]; rw [hτH]; linarith
          have hm₂ : mid ≤ (d T₂).radius := hmLt.le.trans hLmono
          have hcont : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
            simpa only [PParabolic.Analysis.spatialLength_eq_norm,PParabolic.HilbertVec.ofVecL_apply] using (PParabolic.HilbertVec.ofVecL n).continuous.norm
          have hcl : closure (PParabolic.euclideanBall (n := n) mid) ⊆ {x | PParabolic.spatialLength x ≤ mid} :=
            closure_minimal (fun _ h => (show PParabolic.spatialLength _ < mid from h).le) (isClosed_Iic.preimage hcont)
          have hnot : z.1 ∉ closure (PParabolic.euclideanBall (n := n) mid) := by
            intro hmem
            apply hx
            change PParabolic.spatialLength z.1 < L T₁
            exact (hcl hmem).trans_lt hmLt
          have hstab := PParabolic.Capacity.Internal.Capacity.compact_potential_zero_extension_stabilizes hn p R a b t₁ τ
            hR ha hbt₁ ht₁τ K hK hsource dm (d T₂) rfl rfl rfl rfl rfl rfl
            le_rfl hm₂ (by dsimp [dm]; linarith) (by dsimp [d]; linarith [hτH,hHmono])
          have he := hstab.2.1 z ⟨⟨hx₂,hnot⟩,hbt,hzH⟩
          have he' : (PParabolic.balayage p.val (L T₂) b (K.indicator (fun _ => a)) z).toReal = 0 := by
            simpa only [d,PParabolic.Capacity.obstacle,EReal.toReal_zero] using congrArg EReal.toReal he
          simp [P,ht,hx,hx₂,he']
        · simp [P,ht,hx,hx₂]
  · intro T
    refine ⟨d T,rfl,rfl,rfl,?_,?_,?_⟩
    · exact (hHT T).trans (by linarith)
    · apply hμmaps (d T) rfl rfl rfl
      · have hle : t₂+1 ≤ H T := by dsimp [H]; linarith [le_max_right T t₂]
        have hmono := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_mono p.val p.property (R+1) a b ha.le hle
        change PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (R+1) a b (t₂+1) + 3 ≤ L T
        dsimp [L]
        linarith
      · change t₂ < H T + 1
        exact (hHt₂ T).trans (by linarith)
    · intro z
      simp only [P,d,PParabolic.Capacity.obstacle]
  · intro T
    refine ⟨L T, ?_⟩
    intro e heK hea heb heL _heT
    let τ := max T t₂ + 1
    have ht₂τ : t₂ ≤ τ := by dsimp [τ]; linarith [le_max_right T t₂]
    have hτH : τ + 1 = H T := by dsimp [τ,H]; ring
    have ht₁τ : t₁ ≤ τ := ht₁t₂.trans ht₂τ
    have hsource : K ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ τ := by
      intro y hy
      have hy' := hKbox hy
      exact ⟨hy'.1,hy'.2.1,hy'.2.2.trans ht₂τ⟩
    have hRe : R < e.radius := (hRL T).trans_le heL
    have hbc : e.bottom < τ+2 := by rw [heb]; linarith [hbt₁,ht₁τ]
    have hKc : e.compactSet ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall e.radius) e.bottom (τ+2) := by
      rw [heK,heb]
      intro y hy
      have hy' := hsource hy
      exact ⟨hy'.1.trans hRe,hbt₁.trans_le hy'.2.1,by linarith [hy'.2.2]⟩
    let ea : PParabolic.CapacityDatum n := { e with top := τ+2, bottom_lt_top := hbc, subset := hKc }
    have hthreshold : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (R+1) a b (τ+1) + 3 ≤ (d T).radius := by
      change PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (R+1) a b (τ+1) + 3 ≤ L T
      rw [hτH]
      dsimp [L]
      linarith
    have hstable := PParabolic.Capacity.Internal.Capacity.compact_potential_zero_extension_stabilizes hn p R a b t₁ τ
      hR ha hbt₁ ht₁τ K hK hsource (d T) ea rfl heK rfl hea rfl heb
      hthreshold heL (by dsimp [d]; linarith [hτH]) (by dsimp [ea]; linarith)
    have hL₀ : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (R+1) a b (t₂+1) + 3 ≤ e.radius := by
      have hle : t₂+1 ≤ H T := by dsimp [H]; linarith [le_max_right T t₂]
      have hmono := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_mono p.val p.property (R+1) a b ha.le hle
      have hlarge : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (R+1) a b (t₂+1) + 3 ≤ L T := by
        dsimp [L]
        linarith
      exact hlarge.trans heL
    have hmapTop := PParabolic.Capacity.Internal.Capacity.compact_riesz_measure_independent_of_top hn p.val (Or.inr p.property)
      e (τ+2) hbc hKc
    have hmapEa := hμmaps ea heK hea heb hL₀ (by dsimp [ea]; linarith [ht₂τ])
    refine ⟨?_,hmapTop.trans hmapEa⟩
    intro z hzT
    have hzH : z.2 < τ+1 := by dsimp [τ]; linarith [le_max_left T t₂]
    constructor
    · rintro (hzero | hout)
      · simp [P,hzero]
      · by_cases ht : z.2 ≤ b
        · simp [P,ht]
        · have hnsmall : z.1 ∉ PParabolic.euclideanBall (L T) := by
            intro hx
            exact hout (lt_of_lt_of_le hx heL)
          simp [P,ht,hnsmall]
    · intro hbt hx
      by_cases hsmall : z.1 ∈ PParabolic.euclideanBall (L T)
      · have heq := hstable.1 z ⟨hsmall,hbt,hzH⟩
        simpa only [P,not_le_of_gt hbt,if_false,indicator_of_mem hsmall,d,ea,PParabolic.Capacity.obstacle]
          using congrArg EReal.toReal heq
      · let mid : ℝ := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (R+1) a b (τ+1) + 3
        have hmidR : R < mid := by
          have h := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_lower p.val p.property (R+1) a b (τ+1) ha.le (by linarith [hbt₁,ht₁τ])
          dsimp [mid]
          linarith
        have hmidpos : 0 < mid := hR.trans hmidR
        let dm : PParabolic.CapacityDatum n :=
          ⟨mid,b,τ+2,a,K,hmidpos,by linarith [hbt₁,ht₁τ],ha,hK,
            by intro y hy; have h := hsource hy; exact ⟨h.1.trans hmidR,hbt₁.trans_le h.2.1,by linarith [h.2.2]⟩⟩
        have hmLt : mid < L T := by dsimp [mid,L]; rw [hτH]; linarith
        have hmE : mid ≤ ea.radius := hmLt.le.trans heL
        have hcont : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
          simpa only [PParabolic.Analysis.spatialLength_eq_norm,PParabolic.HilbertVec.ofVecL_apply] using (PParabolic.HilbertVec.ofVecL n).continuous.norm
        have hcl : closure (PParabolic.euclideanBall (n := n) mid) ⊆ {x | PParabolic.spatialLength x ≤ mid} :=
          closure_minimal (fun _ h => (show PParabolic.spatialLength _ < mid from h).le) (isClosed_Iic.preimage hcont)
        have hnot : z.1 ∉ closure (PParabolic.euclideanBall (n := n) mid) := by
          intro hmem
          apply hsmall
          change PParabolic.spatialLength z.1 < L T
          exact (hcl hmem).trans_lt hmLt
        have hzstab := PParabolic.Capacity.Internal.Capacity.compact_potential_zero_extension_stabilizes hn p R a b t₁ τ
          hR ha hbt₁ ht₁τ K hK hsource dm ea rfl heK rfl hea rfl heb
          le_rfl hmE (by dsimp [dm]; linarith) (by dsimp [ea]; linarith)
        have hzval := hzstab.2.1 z ⟨⟨hx,hnot⟩,hbt,hzH⟩
        have hzval' : (PParabolic.balayage p.val e.radius e.bottom (PParabolic.Capacity.obstacle e) z).toReal = 0 := by
          simpa only [ea,PParabolic.Capacity.obstacle,EReal.toReal_zero] using congrArg EReal.toReal hzval
        simp [P,not_le_of_gt hbt,hsmall,hzval']

end Wiener.Necessity
