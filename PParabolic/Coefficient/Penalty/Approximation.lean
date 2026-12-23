/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Coefficient.Penalty.Definitions
public import PParabolic.Coefficient.Foundations.Obstacle
public import PParabolic.Coefficient.Capacity.ParabolicCapacity
import PParabolic.Coefficient.Penalty.Basic
import PParabolic.Coefficient.Penalty.Limit
import PParabolic.Coefficient.Equation.SourceRestriction
import PParabolic.Coefficient.Capacity.ParabolicCapacityCharacterization

/-!
Proves admissibility of the penalty reaction measure and capacity bounds on
its mass and the solution's full-ray gradient energy. Combines these bounds
with convergence to the obstacle potential and a compact source restriction estimate.
-/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace PParabolic.Coefficient.Internal

/-- The actual penalty density is an admissible source on the full reference ray
and its mass is bounded by the capacity of the obstacle support. -/
theorem _root_.PParabolic.Coefficient.Internal.penaltyCapacityAdmissibility {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) (ν Λ : ℝ)
    (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Q : ReferenceCylinder n) (a : ℝ) (ha : 0 ≤ a)
    (ψ : ObstacleDatum Q.domain Q.bottom) (hψ : Continuous ψ.function)
    (hψa : ∀ z, ψ.function z ≤ a) (hψQ : tsupport ψ.function ⊆ cylinder Q)
    (haPos : 0 < a) (k : PositiveIndex) (u : Space n × ℝ → ℝ)
    (G : Space n × ℝ → HilbertVec n) (hu : HasPenaltyRay p A Q ψ k u G)
    (hc : ∀ T, Q.bottom < T → HasClosedZeroValues Q.domain Q.bottom T u) :
    penaltyMeasure Q (penaltySource k ψ.function u) ∈ admissibleSources p A
        (⟨Q, a, tsupport ψ.function, haPos, ψ.compactSupport, hψQ⟩ :
          PParabolic.Coefficient.CapacityDatum n) ∧
    (∫ z in continuation Q.domain Q.bottom, penaltySource k ψ.function u z) ≤
      PParabolic.Coefficient.parabolicCapacity hn p hp ν Λ ν₁ A
        (⟨Q, a, tsupport ψ.function, haPos, ψ.compactSupport, hψQ⟩ :
          PParabolic.Coefficient.CapacityDatum n) := by
  let Ω := continuation Q.domain Q.bottom
  let S (T : ℝ) := spaceTimeCylinder Q.domain.carrier Q.bottom T
  let f := penaltySource k ψ.function u
  let d : CapacityDatum n := ⟨Q, a, tsupport ψ.function, haPos, ψ.compactSupport, hψQ⟩
  let ρ : Measure Ω := volume.comap Subtype.val
  let μ := penaltyMeasure Q f
  have hΩ : IsOpen Ω := isOpen_continuation Q.domain Q.bottom
  have hS (T : ℝ) : IsOpen (S T) := Q.domain.isOpen.prod isOpen_Ioo
  have hsub (T : ℝ) : S T ⊆ closure Q.domain.carrier ×ˢ Icc Q.bottom T :=
    prod_mono subset_closure Ioo_subset_Icc_self
  have hcont : ContinuousOn u Ω := by
    intro z hz
    have hzT : z.2 < z.2 + 1 := lt_add_one _
    have hzS : z ∈ S (z.2 + 1) := ⟨hz.1, hz.2, hzT⟩
    have huS := (hc _ (hz.2.trans hzT)).1.mono (hsub _)
    exact ((huS z hzS).continuousAt ((hS _).mem_nhds hzS)).continuousWithinAt
  have hbound : ∀ z ∈ Ω, 0 ≤ u z ∧ u z ≤ a := by
    intro z hz
    have hzT : z.2 < z.2 + 1 := lt_add_one _
    have hT : Q.bottom < z.2 + 1 := hz.2.trans hzT
    obtain ⟨v, hvae, hvc, hvbound, _⟩ :=
      penaltyClosedHorizonContinuity hn p hp ν Λ ν₁ A Q a ha ψ hψ hψa hψQ k u G hu _ hT
    have heq : EqOn v u (S (z.2 + 1)) :=
      Measure.eqOn_open_of_ae_eq hvae (hS _) (hvc.1.mono (hsub _)) ((hc _ hT).1.mono (hsub _))
    have hzS : z ∈ S (z.2 + 1) := ⟨hz.1, hz.2, hzT⟩
    exact heq hzS ▸ hvbound z (hsub _ hzS)
  have hRiesz : IsRieszMeasureWith p A Ω u G μ :=
    Internal.penaltyRayRieszMeasureWith p (ν := ν) (Λ := Λ) A Q a ha ψ hψ hψa k u G hu hcont
      (fun z hz => (hbound z hz).1)
  let K : Set Ω := Subtype.val ⁻¹' tsupport ψ.function
  have hK : IsClosed K := isClosed_closure.preimage continuous_subtype_val
  have hcompl : μ Kᶜ = 0 := by
    change (ρ.withDensity fun z : Ω => ENNReal.ofReal (f z.val)) Kᶜ = 0
    rw [withDensity_apply _ hK.measurableSet.compl, ← lintegral_zero]
    apply setLIntegral_congr_fun hK.measurableSet.compl
    intro z hz
    change ENNReal.ofReal ((k.val : ℝ) * max (ψ.function z.val - u z.val) 0) = 0
    rw [image_eq_zero_of_notMem_tsupport hz,
      max_eq_right (sub_nonpos.mpr (hbound z.val z.property).1), mul_zero, ENNReal.ofReal_zero]
  have hsupp : μ.support ⊆ K := Measure.support_subset_of_isClosed hK hcompl
  obtain ⟨η, hη, hηc, hηQ, hη01, hηone⟩ :=
    Analysis.Internal.exists_smooth_compact_cutoff ψ.compactSupport.isCompact (isOpen_cylinder Q) hψQ
  obtain ⟨V, hVo, hψV, hV⟩ := mem_nhdsSet_iff_exists.mp hηone
  obtain ⟨C, hC⟩ := penaltyUniformMassEnergy hn p hp ν Λ ν₁ A Q a haPos η hη hηc hηQ hη01
  obtain ⟨hint, _, _, _, w, hw, hwrep⟩ :=
    hC ψ hψ hψa (hψV.trans (interior_maximal hV hVo)) k u G hu
  obtain ⟨c, hbc, hcψ⟩ : ∃ c : ℝ, Q.bottom < c ∧ ∀ z ∈ tsupport ψ.function, c ≤ z.2 := by
    by_cases hne : (tsupport ψ.function).Nonempty
    · obtain ⟨z₀, hz₀, hmin⟩ := ψ.compactSupport.isCompact.exists_isMinOn hne
        continuous_snd.continuousOn
      exact ⟨z₀.2, (hψQ hz₀).2.1, hmin⟩
    · exact ⟨Q.top, Q.bottom_lt_top, fun z hz => (hne ⟨z, hz⟩).elim⟩
  have hstart := Internal.penalty_zero_on_source_free_start hn p hp ν Λ ν₁ A Q a ha ψ hψ hψa hψQ
    hbc hcψ k u G hu hcont
  have hzero : HasZeroReferenceValues p Q.domain Q.bottom u :=
    ⟨hcont.aestronglyMeasurable hΩ.measurableSet, ⟨w, hw, hwrep.mono fun _ ht => ht.1⟩,
      Internal.penalty_initial_average_of_zero_slab Q.domain hbc u (fun _ hz => hstart hz)⟩
  have hadm : μ ∈ admissibleSources p A d := ⟨hsupp, u, hbound, ⟨G, hRiesz⟩, hzero⟩
  refine ⟨hadm, ?_⟩
  have hμK : μ K = μ univ := by
    calc
      μ K = μ K + μ Kᶜ := by rw [hcompl, add_zero]
      _ = μ univ := measure_add_measure_compl hK.measurableSet
  have hnonneg (z : Space n × ℝ) : 0 ≤ f z :=
    mul_nonneg (Nat.cast_nonneg k.val) (le_max_right _ _)
  have hmass : μ K = ENNReal.ofReal (∫ z in Ω, f z) := by
    rw [hμK]
    change (ρ.withDensity fun z : Ω => ENNReal.ofReal (f z.val)) univ = _
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hint' : Integrable (fun z : Ω => f z.val) ρ :=
      (integrableOn_iff_comap_subtypeVal hΩ.measurableSet).mp hint
    rw [← ofReal_integral_eq_lintegral_ofReal hint' (Eventually.of_forall fun z => hnonneg z.val),
      integral_subtype_comap hΩ.measurableSet f]
  let m := parabolicCapacity hn p hp ν Λ ν₁ A d
  have hcap := (parabolicCapacity_characterization hn p hp ν Λ ν₁ A d m).mpr rfl
  change (∫ z in Ω, f z) ≤ m
  apply (ENNReal.ofReal_le_ofReal_iff hcap.1.1).mp
  rw [← hmass, hcap.2.1]
  exact le_sSup ⟨μ, hadm, rfl⟩

open FunctionSpaces.Evolution (terminalTime) in
/-- The capacity of the obstacle support controls the penalty mass and its full-ray energy. -/
theorem _root_.PParabolic.Coefficient.Internal.penaltyCapacityBounds {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) (ν Λ : ℝ)
    (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Q : ReferenceCylinder n) (a : ℝ) (ha : 0 ≤ a)
    (ψ : ObstacleDatum Q.domain Q.bottom) (hψ : Continuous ψ.function)
    (hψa : ∀ z, ψ.function z ≤ a) (hψQ : tsupport ψ.function ⊆ cylinder Q)
    (haPos : 0 < a) (k : PositiveIndex) (u : Space n × ℝ → ℝ)
    (G : Space n × ℝ → HilbertVec n) (hu : HasPenaltyRay p A Q ψ k u G) :
    (∫ z in continuation Q.domain Q.bottom, penaltySource k ψ.function u z) ≤
      PParabolic.Coefficient.parabolicCapacity hn p hp ν Λ ν₁ A
        (⟨Q, a, tsupport ψ.function, haPos, ψ.compactSupport, hψQ⟩ :
          PParabolic.Coefficient.CapacityDatum n) ∧
    IntegrableOn (fun z => ‖G z‖ ^ p.val) (continuation Q.domain Q.bottom) ∧
    gradientEnergy p (continuation Q.domain Q.bottom) G ≤
      (a / ν) * PParabolic.Coefficient.parabolicCapacity hn p hp ν Λ ν₁ A
        (⟨Q, a, tsupport ψ.function, haPos, ψ.compactSupport, hψQ⟩ :
          PParabolic.Coefficient.CapacityDatum n) := by
  let Ω := continuation Q.domain Q.bottom
  let T (j : ℕ) := Q.bottom + (j : ℝ) + 1
  let S (j : ℕ) := spaceTimeCylinder Q.domain.carrier Q.bottom (T j)
  let f := penaltySource k ψ.function u
  let g (z : Space n × ℝ) := ‖G z‖ ^ p.val
  let m := parabolicCapacity hn p hp ν Λ ν₁ A
    (⟨Q, a, tsupport ψ.function, haPos, ψ.compactSupport, hψQ⟩ : CapacityDatum n)
  have hT (j : ℕ) : Q.bottom < T j :=
    (le_add_of_nonneg_right (Nat.cast_nonneg j)).trans_lt (lt_add_one _)
  have hcover : (⋃ j, S j) = Ω := Internal.penalty_slab_cover Q.domain Q.bottom
  obtain ⟨v, hv, hc, _, _⟩ :=
    Internal.penalty_continuous_ray hn p hp ν Λ ν₁ A Q a ha ψ hψ hψa hψQ k u G hu
  have huv : u =ᵐ[volume.restrict Ω] v := by
    change ∀ᵐ z ∂volume.restrict Ω, u z = v z
    rw [← hcover, ae_restrict_iUnion_iff]
    intro j
    let r (z : Space n × ℝ) (s : ℝ) := (k.val : ℝ) * max (ψ.function z - s) 0
    have hr (z : Space n × ℝ) : Antitone (r z) := fun _ _ hst =>
      mul_le_mul_of_nonneg_left (max_le_max (sub_le_sub_left hst (ψ.function z)) le_rfl)
        (Nat.cast_nonneg _)
    exact Internal.zero_slab_reaction_unique p (ν := ν) (Λ := Λ) A Q.domain (hT j) r hr
      (hv (T j) (hT j)) (hu (T j) (hT j))
  have hmass : (∫ z in Ω, f z) ≤ m := by
    have hf : f =ᵐ[volume.restrict Ω] penaltySource k ψ.function v :=
      huv.mono fun z hz => by simp only [f, penaltySource, hz]
    rw [integral_congr_ae hf]
    exact (penaltyCapacityAdmissibility hn p hp ν Λ ν₁ A Q a ha ψ hψ hψa hψQ
      haPos k v G hv hc).2
  refine ⟨hmass, ?_⟩
  have hν := IsPStructure.ν_pos (p := p) (ν := ν) (Λ := Λ) (𝒜 := A)
  have hfactor : 0 ≤ a / ν := div_nonneg ha hν.le
  have hm : 0 ≤ m :=
    (integral_nonneg fun z => mul_nonneg (Nat.cast_nonneg k.val) (le_max_right _ _)).trans hmass
  have hg₀ (z : Space n × ℝ) : 0 ≤ g z := Real.rpow_nonneg (norm_nonneg _) _
  have hslab (j : ℕ) :
      IntegrableOn g (S j) ∧ (∫ z in S j, g z) ≤ (a / ν) * m := by
    have huj := hu (T j) (hT j)
    have hG := Internal.slab_gradient_memLp p (ν := ν) (Λ := Λ) Q.domain huj.1 huj.2.1
    obtain ⟨P, _, hP⟩ := huj.2.2
    have hE := penaltyFiniteEnergy hn p hp ν Λ ν₁ A Q a ha ψ hψ hψa hψQ haPos
      k u G hu (T j) (hT j) P hP
    have hP₀ : 0 ≤ (1 / 2 : ℝ) * ‖P (terminalTime (hT j))‖ ^ 2 := by positivity
    refine ⟨?_, ?_⟩
    · change Integrable g (volume.restrict (spaceTimeCylinder Q.domain.carrier Q.bottom (T j)))
      rw [← Internal.slab_measure]
      simpa only [g, p.q_toReal] using hG.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
    · calc
        (∫ z in S j, g z) ≤ (a / ν) * (∫ z in Ω, f z) := by
          change (1 / 2 : ℝ) * ‖P (terminalTime (hT j))‖ ^ 2 +
            ν * (∫ z in S j, g z) ≤ a * (∫ z in Ω, f z) at hE
          rw [div_mul_eq_mul_div, le_div_iff₀ hν, mul_comm _ ν]
          linarith only [hE, hP₀]
        _ ≤ (a / ν) * m := mul_le_mul_of_nonneg_left hmass hfactor
  have hdir : Directed (· ⊆ ·) S := by
    apply Monotone.directed_le
    intro i j hij
    exact Internal.penalty_slab_subset Q.domain (by dsimp [T]; gcongr)
  have hgL : (∫⁻ z in Ω, ENNReal.ofReal (g z)) ≤ ENNReal.ofReal ((a / ν) * m) := by
    rw [← hcover, setLIntegral_iUnion_of_directed _ hdir]
    refine iSup_le fun j => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hslab j).1 (Eventually.of_forall hg₀)]
    exact ENNReal.ofReal_le_ofReal (hslab j).2
  have hgmeas : AEStronglyMeasurable g (volume.restrict Ω) := by
    rw [← hcover, aestronglyMeasurable_iUnion_iff]
    exact fun j => (hslab j).1.aestronglyMeasurable
  have hgint : IntegrableOn g Ω :=
    ⟨hgmeas, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hg₀)).mpr
      (hgL.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hgint, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hgint (Eventually.of_forall hg₀)] at hgL
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hfactor hm)).mp hgL

/-- In `lem:penalty`, the continuous penalty rays converge to the obstacle
potential, with convergence of the reaction measures and capacity bounds. -/
theorem _root_.PParabolic.Coefficient.Internal.penaltyApproximation {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) (ν Λ : ℝ)
    (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Q : ReferenceCylinder n) (a : ℝ) (ha : 0 ≤ a)
    (ψ : ObstacleDatum Q.domain Q.bottom) (hψ : Continuous ψ.function)
    (hψa : ∀ z, ψ.function z ≤ a) (hψQ : tsupport ψ.function ⊆ cylinder Q) :
    ∃ (u : PositiveIndex → Space n × ℝ → ℝ) (G : PositiveIndex → Space n × ℝ → HilbertVec n),
      (∀ k, HasPenaltyRay p A Q ψ k (u k) (G k)) ∧
      (∀ k z, z ∈ continuation Q.domain Q.bottom → 0 ≤ u k z ∧
        u k z ≤ u (⟨k.val + 1, Nat.succ_pos k.val⟩ : PositiveIndex) z ∧
        u (⟨k.val + 1, Nat.succ_pos k.val⟩ : PositiveIndex) z ≤ a) ∧
      (∀ k T, Q.bottom < T → HasClosedZeroValues Q.domain Q.bottom T (u k)) ∧
      ∃ (v : Space n × ℝ → ℝ) (m : Measure (continuation Q.domain Q.bottom)),
        IsObstaclePotential p A Q ψ v ∧ ContinuousOn v (continuation Q.domain Q.bottom) ∧
        TendstoLocallyUniformlyOn u v atTop (continuation Q.domain Q.bottom) ∧
        IsRieszMeasure p A _ v m ∧
        ConvergesOnCompactTests atTop (fun k => penaltyMeasure Q (penaltySource k ψ.function (u k))) m ∧
        ∀ (haPos : 0 < a) k,
          (∫ z in continuation Q.domain Q.bottom, penaltySource k ψ.function (u k) z) ≤
            PParabolic.Coefficient.parabolicCapacity hn p hp ν Λ ν₁ A
              ((⟨Q, a, tsupport ψ.function, haPos, ψ.compactSupport, hψQ⟩ :
                PParabolic.Coefficient.CapacityDatum n)) ∧
          IntegrableOn (fun z => ‖G k z‖ ^ p.val) (continuation Q.domain Q.bottom) ∧
          gradientEnergy p (continuation Q.domain Q.bottom) (G k) ≤
            (a / ν) * PParabolic.Coefficient.parabolicCapacity hn p hp ν Λ ν₁ A
              ((⟨Q, a, tsupport ψ.function, haPos, ψ.compactSupport, hψQ⟩ :
                PParabolic.Coefficient.CapacityDatum n)) := by
  let Ω := continuation Q.domain Q.bottom
  choose w G hw _ _ _ _ _ using fun k =>
    penaltyContinuation hn p hp ν Λ ν₁ A Q a ha ψ hψ hψa hψQ k
  choose u hu hclosed hc hb using fun k =>
    Internal.penalty_continuous_ray hn p hp ν Λ ν₁ A Q a ha ψ hψ hψa hψQ k (w k) (G k) (hw k)
  have hinc (z : Space n × ℝ) (hz : z ∈ Ω) : Monotone (fun k => u k z) := by
    let T := z.2 + 1
    have hzT : z.2 < T := lt_add_one _
    have hsub : spaceTimeCylinder Q.domain.carrier Q.bottom T ⊆ Ω :=
      fun _ hy => ⟨hy.1, hy.2.1⟩
    exact Internal.penalty_order_on_slab hn p hp ν Λ ν₁ A Q a ha ψ hψ hψa hψQ u G hu
      (hz.2.trans hzT) (fun k => (hc k).mono hsub)
      (fun k y hy => (hb k y (hsub hy)).1) z ⟨hz.1, hz.2, hzT⟩
  have horder (k : PositiveIndex) (z : Space n × ℝ) (hz : z ∈ Ω) :
      0 ≤ u k z ∧ u k z ≤ u (⟨k.val + 1, Nat.succ_pos k.val⟩ : PositiveIndex) z ∧
        u (⟨k.val + 1, Nat.succ_pos k.val⟩ : PositiveIndex) z ≤ a :=
    ⟨(hb k z hz).1, hinc z hz (Nat.le_succ k.val), (hb _ z hz).2⟩
  refine ⟨u, G, hu, horder, hclosed, ?_⟩
  rcases ha.eq_or_lt with ha₀ | haPos
  · obtain ⟨_, hz, hv, hm⟩ :=
      penaltyZeroHeight hn p hp ν Λ ν₁ A Q a ha ψ hψ hψa hψQ ha₀.symm u G hu hclosed
    have hlim : TendstoLocallyUniformlyOn u (0 : Space n × ℝ → ℝ) atTop Ω := by
      apply TendstoUniformlyOn.tendstoLocallyUniformlyOn
      apply Metric.tendstoUniformlyOn_iff.mpr
      intro ε hε
      exact Eventually.of_forall fun k z hzu => by simpa only [(hz k z hzu).1, Pi.zero_apply,
        dist_self] using hε
    have hμ (k : PositiveIndex) : penaltyMeasure Q (penaltySource k ψ.function (u k)) = 0 := by
      unfold penaltyMeasure
      rw [show (fun z : Ω => ENNReal.ofReal (penaltySource k ψ.function (u k) z.val)) = 0 by
        funext z
        rw [(hz k z.val z.property).2, ENNReal.ofReal_zero, Pi.zero_apply], withDensity_zero]
    refine ⟨0, 0, hv, continuousOn_const, hlim, hm, ?_, fun h _ => (h.ne ha₀).elim⟩
    intro φ _ _
    simpa only [hμ] using (tendsto_const_nhds (x := ∫ z : Ω, φ z ∂(0 : Measure Ω)))
  · let v (z : Space n × ℝ) : ℝ := ⨆ k, u k z
    have hv : IsObstaclePotential p A Q ψ v :=
      penaltyIdentifyLimit hn p hp ν Λ ν₁ A Q a ha ψ hψ hψa hψQ haPos u G hu hclosed
    have hpoint (z : Space n × ℝ) (hz : z ∈ Ω) :
        Tendsto (fun k => u k z) atTop (𝓝 (v z)) := by
      apply tendsto_atTop_ciSup (hinc z hz)
      exact ⟨a, by rintro _ ⟨k, rfl⟩; exact (hb k z hz).2⟩
    obtain ⟨hvc, hlim⟩ :=
      penaltyLocallyUniform hn p hp ν Λ ν₁ A Q a ha ψ hψ hψa hψQ haPos u G hu hc v hv hpoint horder
    obtain ⟨m, hm, _, hconv⟩ :=
      penaltyRieszConvergence hn p hp ν Λ ν₁ A Q a ha ψ hψ hψa hψQ haPos u G hu hc v hv
    exact ⟨v, m, hv, hvc, hlim, hm, hconv, fun h k =>
      penaltyCapacityBounds hn p hp ν Λ ν₁ A Q a ha ψ hψ hψa hψQ h k (u k) (G k) (hu k)⟩

end PParabolic.Coefficient.Internal

namespace PParabolic.Coefficient.Internal

open PParabolic.Coefficient.Internal
open Coefficient.Internal (obstacleReaction)
open Equation.LocalEnergy.Weak (HasEnergyOn)

/-- The coefficient-field penalty approximations retain their capacity and energy
bounds, and bounded sources satisfy the separate compact restriction estimate. -/
theorem _root_.PParabolic.Coefficient.Internal.structuralPenaltyTransfer {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) (ν Λ : ℝ)
    (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Q₀ : ReferenceCylinder n) (ψ : ObstacleDatum Q₀.domain Q₀.bottom)
    (hψC : Continuous ψ.function) (hψK : tsupport ψ.function ⊆ cylinder Q₀)
    (a : ℝ) (ha : 0 ≤ a) (hψa : ∀ z, ψ.function z ≤ a) :
    ∃ (uj : ℕ → (Space n × ℝ) → ℝ) (Gj : ℕ → (Space n × ℝ) → HilbertVec n)
      (v : (Space n × ℝ) → ℝ) (μ : Measure (continuation Q₀.domain Q₀.bottom)),
      (∀ k : ℕ, 0 < k →
        _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (continuation Q₀.domain Q₀.bottom) (uj k) (Gj k)
          (obstacleReaction k ψ.function (uj k)) ∧
        HasZeroReferenceValues p Q₀.domain Q₀.bottom (uj k) ∧
        (∀ c > Q₀.bottom, ContinuousOn (uj k) (closure Q₀.domain.carrier ×ˢ Icc Q₀.bottom c)) ∧
        (∀ z ∈ continuation Q₀.domain Q₀.bottom, 0 ≤ uj k z ∧ uj k z ≤ uj (k+1) z ∧ uj k z ≤ a) ∧
        (∀ (d : CapacityDatum n), d.toReferenceCylinder = Q₀ →
          d.compactSet = tsupport ψ.function → d.height = a → ∃ m : ℝ, IsRealCapacity p A d m ∧
          (∫ z in continuation Q₀.domain Q₀.bottom, obstacleReaction k ψ.function (uj k) z) ≤ m ∧
          ν * (∫ z in continuation Q₀.domain Q₀.bottom, ‖Gj k z‖ ^ p.val) ≤ a * m)) ∧
      (∀ z : continuation Q₀.domain Q₀.bottom, (v z.val : EReal) = balayage p A Q₀.domain Q₀.bottom ψ z) ∧
      TendstoLocallyUniformlyOn uj v atTop (continuation Q₀.domain Q₀.bottom) ∧
      IsRieszMeasure p A (continuation Q₀.domain Q₀.bottom) v μ ∧
      (∀ φ : Analysis.smoothTestSubmodule (continuation Q₀.domain Q₀.bottom),
        Tendsto (fun k => ∫ z in continuation Q₀.domain Q₀.bottom,
          obstacleReaction k ψ.function (uj k) z * φ.val z) atTop
          (𝓝 (∫ z : continuation Q₀.domain Q₀.bottom, φ.val z.val ∂μ))) ∧
      ∀ (d : CapacityDatum n), cylinder d.toReferenceCylinder ⊆ cylinder Q₀ → d.height = a →
        ∀ (u f : (Space n × ℝ) → ℝ) (G : (Space n × ℝ) → HilbertVec n),
          _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (cylinder Q₀) u G f →
          HasEnergyOn p Q₀.domain.carrier Q₀.bottom Q₀.top u G →
          (∃ M : ℝ, ∀ᵐ z ∂volume.restrict (cylinder Q₀), f z ≤ M) →
          (∀ᵐ z ∂volume.restrict (cylinder Q₀), 0 ≤ f z ∧ 0 ≤ u z ∧ u z ≤ a) →
          ∃ m : ℝ, IsRealCapacity p A d m ∧ (∫ z in d.compactSet, f z) ≤ m := by
  let Ω := continuation Q₀.domain Q₀.bottom
  have hΩ := isOpen_continuation Q₀.domain Q₀.bottom
  obtain ⟨u, G, hu, horder, hclosed, v, μ, hv, _, hlim, hμ, hconv, hbudget⟩ :=
    penaltyApproximation hn p hp ν Λ ν₁ A Q₀ a ha ψ hψC hψa hψK
  have hc (k : PositiveIndex) : ContinuousOn (u k) Ω := by
    intro z hz
    let T := z.2 + 1
    let S := spaceTimeCylinder Q₀.domain.carrier Q₀.bottom T
    have hzT : z.2 < T := lt_add_one _
    have hzS : z ∈ S := ⟨hz.1, hz.2, hzT⟩
    have hS : IsOpen S := Q₀.domain.isOpen.prod isOpen_Ioo
    have huS := (hclosed k T (hz.2.trans hzT)).1.mono
      (prod_mono subset_closure Ioo_subset_Icc_self)
    exact ((huS z hzS).continuousAt (hS.mem_nhds hzS)).continuousWithinAt
  let f (k : PositiveIndex) := penaltySource k ψ.function (u k)
  have hfcont (k : PositiveIndex) : ContinuousOn (f k) Ω :=
    continuousOn_const.mul ((hψC.continuousOn.sub (hc k)).sup continuousOn_const)
  have hf₀ (k : PositiveIndex) (z : Space n × ℝ) : 0 ≤ f k z :=
    mul_nonneg (Nat.cast_nonneg k.val) (le_max_right _ _)
  have hpair (k : PositiveIndex) (φ : Analysis.smoothTestSubmodule Ω) :
      (∫ z : Ω, φ.val z.val ∂penaltyMeasure Q₀ (f k)) = ∫ z in Ω, f k z * φ.val z := by
    have hcont : Continuous fun z : Ω => f k z.val := (hfcont k).domRestrict
    unfold penaltyMeasure
    rw [integral_withDensity_eq_integral_toReal_smul hcont.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hf₀ _ _), smul_eq_mul]
    exact integral_subtype_comap hΩ.measurableSet (fun z => f k z * φ.val z)
  have hweak (k : PositiveIndex) : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A Ω (u k) (G k) (f k) := by
    have hr := Internal.penaltyRayRieszMeasureWith p (ν := ν) (Λ := Λ) A Q₀ a ha ψ hψC hψa k
      (u k) (G k) (hu k) (hc k) (fun z hz => (horder k z hz).1)
    have hLp : MemLp (f k) ∞ (volume.restrict Ω) := by
      apply memLp_top_of_bound ((hfcont k).aestronglyMeasurable hΩ.measurableSet) ((k.val : ℝ) * a)
      filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz
      rw [Real.norm_eq_abs, abs_of_nonneg (hf₀ k z)]
      exact mul_le_mul_of_nonneg_left
        (max_le ((sub_le_self _ (horder k z hz).1).trans (hψa z)) ha) (Nat.cast_nonneg _)
    exact ⟨⟨hΩ, hr.1.localBochnerSobolev, hr.1.coherent, hr.1.integrableTests, hLp⟩,
      fun φ => (hr.2.2.2 φ).trans (hpair k φ)⟩
  obtain ⟨η, hη, hηc, hηQ, hη01, hηone⟩ :=
    Analysis.Internal.exists_smooth_compact_cutoff ψ.compactSupport.isCompact (isOpen_cylinder Q₀) hψK
  obtain ⟨V, hVo, hψV, hV⟩ := mem_nhdsSet_iff_exists.mp hηone
  -- The positive auxiliary height supplies the lateral profile also when a = 0.
  obtain ⟨_, hprofile⟩ :=
    penaltyUniformMassEnergy hn p hp ν Λ ν₁ A Q₀ (a + 1) (by linarith only [ha])
      η hη hηc hηQ hη01
  obtain ⟨c, hbc, hcψ⟩ : ∃ c : ℝ, Q₀.bottom < c ∧ ∀ z ∈ tsupport ψ.function, c ≤ z.2 := by
    by_cases hne : (tsupport ψ.function).Nonempty
    · obtain ⟨z, hz, hmin⟩ := ψ.compactSupport.isCompact.exists_isMinOn hne
        continuous_snd.continuousOn
      exact ⟨z.2, (hψK hz).2.1, hmin⟩
    · exact ⟨Q₀.top, Q₀.bottom_lt_top, fun z hz => (hne ⟨z, hz⟩).elim⟩
  have hzero (k : PositiveIndex) : HasZeroReferenceValues p Q₀.domain Q₀.bottom (u k) := by
    have hside := (hprofile ψ hψC (fun z => (hψa z).trans (le_add_of_nonneg_right zero_le_one))
      (hψV.trans (interior_maximal hV hVo)) k (u k) (G k) (hu k)).2.2.2.2
    have hstart := Internal.penalty_zero_on_source_free_start hn p hp ν Λ ν₁ A Q₀ a ha ψ hψC hψa hψK
      hbc hcψ k (u k) (G k) (hu k) (hc k)
    exact hside.zeroReferenceValues ((hc k).aestronglyMeasurable hΩ.measurableSet)
      (Internal.penalty_initial_average_of_zero_slab Q₀.domain hbc (u k) fun _ hz => hstart hz)
  -- Extend the positive-index family at zero by repeating the first approximant.
  let index (k : ℕ) : PositiveIndex := ⟨max 1 k, lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩
  have hi {k : ℕ} (hk : 0 < k) : index k = ⟨k, hk⟩ :=
    Subtype.ext (max_eq_right (Nat.succ_le_of_lt hk))
  have hindex : Tendsto index atTop atTop :=
    tendsto_atTop_atTop_of_monotone (fun _ _ h => max_le_max_left 1 h)
      (fun k => ⟨k.val, by rw [hi k.property]⟩)
  have hsource {k : ℕ} (hk : 0 < k) : obstacleReaction k ψ.function (u (index k)) = f (index k) := by
    change obstacleReaction k ψ.function (u (index k)) =
      obstacleReaction (index k).val ψ.function (u (index k))
    conv_rhs => rw [show (index k).val = k from congrArg Subtype.val (hi hk)]
  refine ⟨u ∘ index, G ∘ index, v, μ, ?_, hv, ?_, hμ, ?_, ?_⟩
  · intro k hk
    have hk' : (index k).val = k := congrArg Subtype.val (hi hk)
    have hsucc : index (k + 1) = ⟨(index k).val + 1, Nat.succ_pos _⟩ :=
      (hi (Nat.succ_pos k)).trans (Subtype.ext (by rw [hk']))
    refine ⟨by simpa only [Function.comp_apply, hsource hk] using hweak (index k),
      hzero (index k), fun T hT => (hclosed (index k) T hT).1, ?_, ?_⟩
    · intro z hz
      have hb := horder (index k) z hz
      rw [← hsucc] at hb
      exact ⟨hb.1, hb.2.1, hb.2.1.trans hb.2.2⟩
    · intro d hdQ hdK hda
      have haPos : 0 < a := hda ▸ d.height_pos
      let d₀ : CapacityDatum n := ⟨Q₀, a, tsupport ψ.function, haPos, ψ.compactSupport, hψK⟩
      have hd : d = d₀ := by
        obtain ⟨Q, b, K, hb, hK, hsub⟩ := d
        change Q = Q₀ at hdQ
        change b = a at hda
        change K = tsupport ψ.function at hdK
        subst Q b K
        rfl
      let m := parabolicCapacity hn p hp ν Λ ν₁ A d
      have hm : IsRealCapacity p A d m :=
        ((parabolicCapacity_characterization hn p hp ν Λ ν₁ A d m).mpr rfl).1
      have hb := hbudget haPos (index k)
      rw [show (⟨Q₀, a, tsupport ψ.function, haPos, ψ.compactSupport, hψK⟩ : CapacityDatum n) = d
        from hd.symm] at hb
      have hν := (inferInstance : IsPStructure p ν Λ A).ν_pos
      refine ⟨m, hm, by simpa only [Function.comp_apply, hsource hk] using hb.1, ?_⟩
      calc
        ν * (∫ z in Ω, ‖G (index k) z‖ ^ p.val) ≤ ν * ((a / ν) * m) :=
          mul_le_mul_of_nonneg_left hb.2.2 hν.le
        _ = a * m := by rw [← mul_assoc, mul_div_cancel₀ _ hν.ne']
  · intro U hU z hz
    obtain ⟨s, hs, h⟩ := hlim U hU z hz
    exact ⟨s, hs, hindex.eventually h⟩
  · intro φ
    let χ := Analysis.Internal.PotentialTheory.restrictSmoothTest φ
    have h := (hconv χ χ.continuous χ.hasCompactSupport).comp hindex
    apply h.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    simpa only [Function.comp_apply, χ, Analysis.Internal.PotentialTheory.restrictSmoothTest_apply,
      hsource hk] using hpair (index k) φ
  · intro d hsub hda w f' J hw henergy _ hbounds
    let m := parabolicCapacity hn p hp ν Λ ν₁ A d
    have hm : IsRealCapacity p A d m :=
      ((parabolicCapacity_characterization hn p hp ν Λ ν₁ A d m).mpr rfl).1
    refine ⟨m, hm, ?_⟩
    exact Internal.bounded_source_restriction hn p hp ν Λ ν₁ A a (hda ▸ d.height_pos)
      Q₀ w f' J hw (hbounds.mono fun _ hz => hz.2) (hbounds.mono fun _ hz => hz.1) d hda hsub henergy

end PParabolic.Coefficient.Internal
