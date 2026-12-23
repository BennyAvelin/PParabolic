/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Coefficient.WholeSpace.Geometry
public import PParabolic.Coefficient.Wiener.Terms.IntrinsicWienerTerm

public import PParabolic.Coefficient.Wiener.Statements
public import PParabolic.Coefficient.Capacity.Cutoffs
public import PParabolic.Coefficient.WholeSpace.ExhaustionProofs
public import PParabolic.Coefficient.Capacity.ParabolicCapacityCharacterization

@[expose] public section

/-! Time bands, radial cuts, and capacity continuity for source neighborhoods. -/

open Set Filter
open scoped Topology
open PParabolic.Capacity.Necessity (dyadicTime)
open PParabolic.Capacity.Internal.Necessity (dyadicTime_pos dyadicTime_predecessor)

namespace PParabolic.Coefficient.Internal

/-- The enlarged source time band has the closed endpoints of `s:enlarged-band`. -/
theorem enlargedBand_eq (j : ℤ) :
    enlargedBand j = Icc (-9 * dyadicTime j / 2) (-3 * dyadicTime j / 2) := rfl

/-- A closed waiting strip meets only the three neighboring enlarged bands. -/
theorem overlappingBandsNeighboring (i j : ℤ) :
    (waitingStrip i ∩ enlargedBand j).Nonempty → i - 1 ≤ j ∧ j ≤ i + 1 := by
  rintro ⟨t, ht, hs⟩
  change t ∈ Icc (-4 * dyadicTime i) (-2 * dyadicTime i) at ht
  rw [enlargedBand_eq] at hs
  have hmono : Antitone dyadicTime := by
    intro k l hkl
    unfold dyadicTime
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact_mod_cast (show -l ≤ -k by omega)
  have hgap (k l : ℤ) (hkl : k + 2 ≤ l) : 4 * dyadicTime l ≤ dyadicTime k := by
    have h₁ := dyadicTime_predecessor (k + 2)
    rw [show k + 2 - 1 = k + 1 by omega] at h₁
    have h₂ := dyadicTime_predecessor (k + 1)
    rw [add_sub_cancel_right] at h₂
    linarith only [h₁, h₂, hmono hkl]
  constructor
  · by_contra h
    have hji : j + 2 ≤ i := by omega
    linarith only [ht.1, hs.2, hgap j i hji, dyadicTime_pos j]
  · by_contra h
    have hij : i + 2 ≤ j := by omega
    linarith only [ht.2, hs.1, hgap i j hij, dyadicTime_pos i]

set_option linter.unusedVariables false in
/-- A nonsaturated intrinsic Wiener term admits an increment strictly below the height. -/
theorem exists_increment_above_intrinsicTerm {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (h₂ : 2 < p.val) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ) (L Cstar : ℝ) (hL : 4 < L) (hC : 0 < Cstar)
    (a : ℝ) (ha : 0 < a) (R₀ : ℝ) (hR₀ : 0 < R₀) (j : {j : ℕ // 0 < j})
    (h : intrinsicWienerTerm hn p (Or.inr h₂) ν Λ ν₁ A Θ hΘ L Cstar hL hC a ha j < a) :
    ∃ bⱼ : ℝ, intrinsicWienerTerm hn p (Or.inr h₂) ν Λ ν₁ A Θ hΘ L Cstar hL hC a ha j < bⱼ ∧
      bⱼ < a := exists_between h

set_option linter.unusedVariables false in
/-- The chosen increment gives the intrinsic radius and time identity of `eq:core-radius`. -/
theorem intrinsicCoreRadius {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (h₂ : 2 < p.val)
    (j : {j : ℕ // 0 < j}) (bⱼ : ℝ) (hb : 0 < bⱼ) :
    let r := intrinsicRadius p j.val bⱼ hb
    r = (bⱼ ^ (p.val - 2) * (intrinsicTime j.val)) ^ (1 / p.val) ∧
      bⱼ ^ (2 - p.val) * r ^ p.val = (intrinsicTime j.val) :=
  ⟨rfl, (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j.val bⱼ hb).2.2⟩

set_option linter.unusedVariables false in
/-- Every trial at or above the chosen increment fails the strict capacity test. -/
theorem intrinsicTrialFailsAboveSupremum {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (h₂ : 2 < p.val) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ) (L Cstar : ℝ) (hL : 4 < L) (hC : 0 < Cstar)
    (a : ℝ) (ha : 0 < a) (j : {j : ℕ // 0 < j}) (bⱼ : ℝ)
    (hbω : intrinsicWienerTerm hn p (Or.inr h₂) ν Λ ν₁ A Θ hΘ L Cstar hL hC a ha j < bⱼ)
    (hba : bⱼ < a) :
    ∀ (q : ℝ) (hq : 0 < q), bⱼ ≤ q → ∀ hqa : q ≤ a,
      parabolicCapacity hn p (Or.inr h₂) ν Λ ν₁ A
        (CapacityDatum.ofBall (intrinsicCapacityData p Θ hΘ L hL a ha j q hq hqa)) ≤
          Cstar * q * intrinsicRadius p j.val q hq ^ n := by
  intro q hq hbq hqa
  apply le_of_not_gt
  intro hpass
  have hqSup :
      q ≤ intrinsicWienerTerm hn p (Or.inr h₂) ν Λ ν₁ A Θ hΘ L Cstar hL hC a ha j := by
    unfold intrinsicWienerTerm
    refine le_csSup ⟨a, ?_⟩ (Or.inl ⟨hq, hqa, hpass⟩)
    rintro x (⟨_, hxa, _⟩ | hx)
    · exact hxa
    · exact (mem_singleton_iff.mp hx).trans_le ha.le
  exact (hbω.trans_le hbq).not_ge hqSup

/-- The two closed radial cuts of a compact set are compact and cover it. -/
theorem coreRemainderCover {n : ℕ} (E : Set (Space n × ℝ)) (hE : IsCompact E) (r : ℝ) :
    IsCompact (innerPiece E r) ∧ IsCompact (outerPiece E r) ∧
      innerPiece E r ∪ outerPiece E r = E := by
  have hlength : Continuous (fun z : Space n × ℝ => spatialLength z.1) :=
    Analysis.continuous_spatialLength.comp continuous_fst
  exact ⟨hE.inter_right (isClosed_le hlength continuous_const),
    hE.inter_right (isClosed_le continuous_const hlength),
    (Capacity.Internal.Necessity.core_remainder_decomposition E r).1⟩

private theorem compact_subset_source_slab {n : ℕ} (C : Set (Space n × ℝ))
    (hC : IsCompact C) (b : ℝ) (hb : C ⊆ {z | b < z.2}) :
    ∃ (r : ℝ) (_ : 0 < r) (T : ℝ) (_ : b < T), C ⊆ euclideanBall r ×ˢ Ioo b T := by
  obtain ⟨m, hm⟩ := hC.bddAbove_image
    (Analysis.continuous_spatialLength.comp continuous_fst).continuousOn
  obtain ⟨s, hs⟩ := hC.bddAbove_image continuous_snd.continuousOn
  refine ⟨max 0 m + 1, (le_max_left _ _).trans_lt (lt_add_one _),
    max b s + 1, (le_max_left _ _).trans_lt (lt_add_one _), ?_⟩
  intro z hz
  exact ⟨(hm ⟨z, hz, rfl⟩).trans_lt ((le_max_right _ _).trans_lt (lt_add_one _)),
    hb hz, (hs ⟨z, hz, rfl⟩).trans_lt ((le_max_right _ _).trans_lt (lt_add_one _))⟩

set_option linter.unusedVariables false in
/-- The aperture capacities of closed thickenings converge from above, with one
centered-ball reference realizing the limit and all sufficiently small thickenings. -/
theorem outerApertureCapacityTendsto {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (h₂ : 2 < p.val)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (a : ℝ) (ha : 0 < a)
    (F : Set (Space n × ℝ)) (hF : IsCompact F) (R : ℝ) (hR : 0 < R)
    (b : ℝ) (hFb : F ⊆ {z | b < z.2}) :
    let capW := fun K : Set (Space n × ℝ) =>
      (sInf {m : ℝ | ∃ (d : PParabolic.Coefficient.CapacityDatum n) (R : ℝ) (hR : 0 < R),
        d.domain = ReferenceDomain.ofBall R hR ∧ d.height = a ∧ d.compactSet = K ∧
          m = parabolicCapacity hn p (Or.inr h₂) ν Λ ν₁ A d})
    let K := F ∩ closedAperture R
    let Kε := fun ε : ℝ => obstacleNeighborhood ε F ∩ closedAperture R
    ∃ (T : ℝ) (hbT : b < T) (Rref : ℝ) (hRref : 0 < Rref) (d₀ : CapacityDatum n),
      d₀.toReferenceCylinder = exhaustionCylinder n Rref b T hRref hbT ∧
      d₀.height = a ∧ d₀.compactSet = K ∧
      parabolicCapacity hn p (Or.inr h₂) ν Λ ν₁ A d₀ = capW K ∧
      MonotoneOn (fun ε : ℝ => capW (Kε ε)) (Ioi 0) ∧
      Tendsto (fun ε : ℝ => capW (Kε ε)) (𝓝[>] (0 : ℝ)) (𝓝 (capW K)) ∧
      IsWholeSpaceCompactCapacity p A b K a (capW K) ∧
      (∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        IsWholeSpaceCompactCapacity p A b (Kε ε) a (capW (Kε ε)) ∧
        ∃ (d : CapacityDatum n), d.toReferenceCylinder = d₀.toReferenceCylinder ∧
          d.height = a ∧ d.compactSet = Kε ε ∧
          parabolicCapacity hn p (Or.inr h₂) ν Λ ν₁ A d = capW (Kε ε)) := by
  intro capW K Kε
  let cap := parabolicCapacity hn p (Or.inr h₂) ν Λ ν₁ A
  let masses (C : Set (Space n × ℝ)) := {m : ℝ | ∃ (d : CapacityDatum n) (L : ℝ) (hL : 0 < L),
    d.domain = ReferenceDomain.ofBall L hL ∧ d.height = a ∧ d.compactSet = C ∧ m = cap d}
  -- Restrict each finite reference for the larger compact to the smaller one.
  have hcapMono {C₁ C₂ : Set (Space n × ℝ)} (hC₁ : IsCompact C₁)
      (hC₂ : IsCompact C₂) (hsub : C₁ ⊆ C₂) : capW C₁ ≤ capW C₂ := by
    obtain ⟨s, hs⟩ := hC₂.bddBelow_image continuous_snd.continuousOn
    have hbottom : C₂ ⊆ {z | s - 1 < z.2} := fun z hz =>
      (sub_lt_self s zero_lt_one).trans_le (hs ⟨z, hz, rfl⟩)
    obtain ⟨L, hL, S, hS, hfit⟩ := compact_subset_source_slab C₂ hC₂ (s - 1) hbottom
    let d₂ : CapacityDatum n := ⟨exhaustionCylinder n L (s - 1) S hL hS, a, C₂, ha, hC₂, hfit⟩
    change sInf (masses C₁) ≤ sInf (masses C₂)
    refine le_csInf ⟨cap d₂, d₂, L, hL, rfl, rfl, rfl, rfl⟩ ?_
    rintro m ⟨d, r, hr, hdom, hh, hset, rfl⟩
    have hsub' : C₁ ⊆ d.compactSet := hset.symm ▸ hsub
    let d₁ : CapacityDatum n :=
      { d with compactSet := C₁, isCompact := hC₁, subset := hsub'.trans d.subset }
    have hbounded : BddBelow (masses C₁) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨e, _, _, _, _, _, rfl⟩
      exact ((parabolicCapacity_characterization hn p (Or.inr h₂) ν Λ ν₁ A e _).mpr rfl).1.1
    exact (csInf_le hbounded ⟨d₁, r, hr, hdom, hh, rfl, rfl⟩).trans
      (Internal.capacityMonoSet hn p (Or.inr h₂) ν Λ ν₁ A d₁ d rfl rfl hsub')

  let H := Analysis.Internal.Comparison.spaceTimeEuclideanHomeomorph n
  have hHF : IsCompact (H '' F) := hF.image H.continuous
  have hcut : IsClosed (closedAperture (n := n) R) := isClosed_closure.prod isClosed_univ
  have hK : IsCompact K := hF.inter_right hcut
  have hKε (ε : ℝ) : IsCompact (Kε ε) :=
    (H.isCompact_preimage.mpr (hHF.cthickening (r := ε))).inter_right hcut
  have hKzero : Kε 0 = K := by
    change H ⁻¹' Metric.cthickening 0 (H '' F) ∩ closedAperture R = K
    rw [Metric.cthickening_zero, hHF.isClosed.closure_eq, preimage_image_eq F H.injective]
  have hNest : Monotone Kε := fun _ _ hle =>
    inter_subset_inter_left _ (preimage_mono (Metric.cthickening_mono hle (H '' F)))
  have hmono : Monotone (fun ε => capW (Kε ε)) := fun i j hij =>
    hcapMono (hKε i) (hKε j) (hNest hij)

  obtain ⟨r, hr, T, hbT, hFfit⟩ := compact_subset_source_slab F hF b hFb
  let U := euclideanBall (n := n) r ×ˢ Ioo b T
  have hU : IsOpen U := (Analysis.isOpen_euclideanBall r).prod isOpen_Ioo
  obtain ⟨δ, hδ, hδfit⟩ := hHF.exists_cthickening_subset_open
    (H.isOpenMap U hU) (image_mono hFfit)
  have hfit (ε : ℝ) (hεδ : ε ≤ δ) : Kε ε ⊆ U := by
    intro z hz
    have hz' : H z ∈ Metric.cthickening ε (H '' F) := hz.1
    obtain ⟨y, hy, heq⟩ := hδfit (Metric.cthickening_mono hεδ _ hz')
    exact H.injective heq ▸ hy

  -- Stabilize every compact in the common slab at the same radius and top.
  obtain ⟨_, M, _, hrM, hstab⟩ :=
    exists_compactFiniteHorizonStabilization hn p (Or.inr h₂) h₂ ν Λ ν₁
      a ha b T T hbT le_rfl r hr
  let Rref := M + 1
  have hMR : M < Rref := lt_add_one _
  have hRref : 0 < Rref := hr.trans (hrM.trans hMR)
  let Q := exhaustionCylinder n Rref b T hRref hbT
  let datum (C : Set (Space n × ℝ)) (hC : IsCompact C) (hCU : C ⊆ U) : CapacityDatum n :=
    ⟨Q, a, C, ha, hC, hCU.trans (prod_mono (fun _ hx => hx.trans (hrM.trans hMR)) subset_rfl)⟩
  have hrealize (C : Set (Space n × ℝ)) (hC : IsCompact C) (hCU : C ⊆ U) :
      cap (datum C hC hCU) = capW C ∧ IsWholeSpaceCompactCapacity p A b C a (capW C) := by
    obtain ⟨m, hm, hmass⟩ := (hstab A C hC hCU).2
    have hcap := (hmass Rref hRref hMR (datum C hC hCU) rfl rfl le_rfl rfl rfl).1
    have hInf : m = capW C :=
      (wholeSpaceCompactCapacityInfimum hn p (Or.inr h₂) ν Λ ν₁ A h₂ C hC a ha b
        (fun z hz => (hCU hz).2.1) m hm).2
    exact ⟨hcap.trans hInf, hInf ▸ hm⟩
  have hKfit : K ⊆ U := inter_subset_left.trans hFfit
  let d₀ := datum K hK hKfit
  have hd₀ := hrealize K hK hKfit

  -- Apply fixed-cylinder continuity along a cofinal sequence of thicknesses.
  let η (i : ℕ) := δ * (1 / 2 : ℝ) ^ i
  have hηpos (i : ℕ) : 0 < η i := mul_pos hδ (pow_pos (by norm_num) _)
  have hηanti : Antitone η := fun i j hij =>
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hij) hδ.le
  have hηle (i : ℕ) : η i ≤ δ := by
    simpa only [η, pow_zero, mul_one] using hηanti (Nat.zero_le i)
  have hηlim : Tendsto η atTop (𝓝 0) := by
    simpa only [η, mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul δ
  have hinter : K = ⋂ i, Kε (η i) := by
    refine subset_antisymm (subset_iInter fun i => ?_) ?_
    · rw [← hKzero]
      exact hNest (hηpos i).le
    · intro z hz
      have hzF : H z ∈ closure (H '' F) := by
        rw [Metric.closure_eq_iInter_cthickening]
        refine mem_iInter₂.mpr fun ρ hρ => ?_
        obtain ⟨i, hi⟩ := (hηlim.eventually_lt_const hρ).exists
        exact Metric.cthickening_mono hi.le _ (mem_iInter.mp hz i).1
      rw [hHF.isClosed.closure_eq] at hzF
      obtain ⟨y, hy, heq⟩ := hzF
      exact ⟨H.injective heq ▸ hy, (mem_iInter.mp hz 0).2⟩
  let d (i : ℕ) := datum (Kε (η i)) (hKε (η i)) (hfit (η i) (hηle i))
  have hseq := (Internal.decreasingCompactCapacity hn p (Or.inr h₂) ν Λ ν₁ A
    d d₀ (fun _ => ⟨rfl, rfl⟩) (fun _ _ hij => hNest (hηanti hij)) hinter).2
  have hdseq : (fun i => cap (d i)) = fun i => capW (Kε (η i)) :=
    funext fun i => (hrealize (Kε (η i)) (hKε (η i)) (hfit (η i) (hηle i))).1
  change Tendsto (fun i => cap (d i)) atTop (𝓝 (cap d₀)) at hseq
  rw [hdseq, hd₀.1] at hseq

  refine ⟨T, hbT, Rref, hRref, d₀, rfl, rfl, rfl, hd₀.1,
    hmono.monotoneOn (Ioi 0), ?_, hd₀.2, ?_⟩
  · apply tendsto_order.2
    refine ⟨fun l hl => eventually_nhdsWithin_of_forall (fun ε hε => ?_), fun u hu => ?_⟩
    · exact hl.trans_le (hKzero ▸ hmono (show 0 ≤ ε from (mem_Ioi.mp hε).le))
    · obtain ⟨i, hi⟩ := (hseq.eventually_lt_const hu).exists
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (hηpos i))]
        with ε hε
      exact (hmono hε.le).trans_lt hi
  · filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hδ)] with ε hε
    have h := hrealize (Kε ε) (hKε ε) (hfit ε hε.le)
    exact ⟨h.2, datum (Kε ε) (hKε ε) (hfit ε hε.le), rfl, rfl, rfl, h.1⟩

private theorem whole_space_mass_le_ball_datum {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (h₂ : 2 < p.val) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (d : CapacityDatum n) (R : ℝ) (hR : 0 < R) (hD : d.domain = ReferenceDomain.ofBall R hR)
    (K : Set (Space n × ℝ)) (hK : IsCompact K) (hsub : K ⊆ d.compactSet)
    (b : ℝ) (hb : K ⊆ {z | b < z.2}) (mass : ℝ)
    (hm : IsWholeSpaceCompactCapacity p A b K d.height mass) :
    mass ≤ parabolicCapacity hn p (Or.inr h₂) ν Λ ν₁ A d := by
  -- Restrict the finite reference to the aperture cut before taking the infimum.
  let e : CapacityDatum n :=
    { d with compactSet := K, isCompact := hK, subset := hsub.trans d.subset }
  rw [(wholeSpaceCompactCapacityInfimum hn p (Or.inr h₂) ν Λ ν₁ A h₂ K hK
    d.height d.height_pos b hb mass hm).2]
  calc
    _ ≤ parabolicCapacity hn p (Or.inr h₂) ν Λ ν₁ A e := by
      refine csInf_le ?_ ?_
      · refine ⟨0, ?_⟩
        rintro _ ⟨f, _, _, _, _, _, rfl⟩
        exact ((parabolicCapacity_characterization hn p (Or.inr h₂) ν Λ ν₁ A f _).mpr rfl).1.1
      · exact ⟨e, R, hR, hD, rfl, rfl, rfl⟩
    _ ≤ _ := Internal.capacityMonoSet hn p (Or.inr h₂) ν Λ ν₁ A e d rfl rfl hsub

open PParabolic.Capacity.Internal.Necessity
  (growthNu growthDelta growth_parameters_and_norm)

private theorem aperture_scale {n : ℕ} (p : Exponent) (h₂ : 2 < p.val)
    (R s : ℝ) (hR : 0 < R) (hs : 0 < s) :
    let q := (R ^ p.val / s) ^ growthDelta p.val
    0 < q ∧ q ^ (p.val - 2) * s = R ^ p.val ∧
      q * R ^ n = R ^ growthNu n p.val * s ^ (-(growthDelta p.val)) := by
  intro q
  have hbase : 0 < R ^ p.val / s := div_pos (Real.rpow_pos_of_pos hR _) hs
  have hpower : growthDelta p.val * (p.val - 2) = 1 :=
    div_mul_cancel₀ _ (sub_pos.mpr h₂).ne'
  have hnu : growthNu n p.val = (n : ℝ) + p.val * growthDelta p.val := by
    rw [(growth_parameters_and_norm n p.val h₂).1]
    unfold growthDelta
    rw [mul_one_div]
  refine ⟨Real.rpow_pos_of_pos hbase _, ?_, ?_⟩
  · dsimp only [q]
    rw [← Real.rpow_mul hbase.le, hpower, Real.rpow_one, div_mul_cancel₀ _ hs.ne']
  · dsimp only [q]
    rw [Real.div_rpow (Real.rpow_nonneg hR.le _) hs.le, ← Real.rpow_mul hR.le,
      hnu, Real.rpow_add hR, Real.rpow_natCast, Real.rpow_neg hs.le, div_eq_mul_inv]
    ring

private theorem aperture_slab_energy (n : ℕ) (p : Exponent) (a R s : ℝ)
    (ha : 0 < a) (hR : 0 < R) (hscale : a ^ (p.val - 2) * s ≤ R ^ p.val) :
    a * R ^ n + a ^ (p.val - 1) * (2 * s) * R ^ ((n : ℝ) - p.val) ≤ 3 * (a * R ^ n) := by
  have hterm : a ^ (p.val - 1) * s * R ^ ((n : ℝ) - p.val) ≤ a * R ^ n := by
    calc
      a ^ (p.val - 1) * s * R ^ ((n : ℝ) - p.val) =
          a * (a ^ (p.val - 2) * s * R ^ ((n : ℝ) - p.val)) := by
        rw [show p.val - 1 = 1 + (p.val - 2) by ring, Real.rpow_add ha, Real.rpow_one]
        ring
      _ ≤ a * (R ^ p.val * R ^ ((n : ℝ) - p.val)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hscale (Real.rpow_nonneg hR.le _))
          ha.le
      _ = a * R ^ n := by
        rw [← Real.rpow_add hR, show p.val + ((n : ℝ) - p.val) = (n : ℝ) by ring,
          Real.rpow_natCast]
  calc
    _ = a * R ^ n + 2 * (a ^ (p.val - 1) * s * R ^ ((n : ℝ) - p.val)) := by ring
    _ ≤ 3 * (a * R ^ n) := by linarith only [hterm]

set_option linter.unusedVariables false in
/-- At the original dyadic apertures, the outer piece has the waiting-scale mass bound. -/
theorem exists_outerApertureCapacity {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (h₂ : 2 < p.val)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (L Cstar : ℝ) (hL : 4 < L) (hC : 0 < Cstar) :
    ∃ (B₀ : ℝ), 0 < B₀ ∧ ∀ (A : StructureOperator n)
      [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
      (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ) (a : ℝ) (ha : 0 < a)
      (R₀ : ℝ) (hR₀ : 0 < R₀) (b : ℝ) (j : {j : ℕ // 0 < j}) (bⱼ : ℝ) (hb : 0 < bⱼ)
      (hbω : intrinsicWienerTerm hn p (Or.inr h₂) ν Λ ν₁ A Θ hΘ L Cstar hL hC a ha j < bⱼ)
      (hba : bⱼ < a),
      let F := outerPiece (finiteComplementPiece Θ R₀ j) (intrinsicRadius p j.val bⱼ hb);
      let r := intrinsicRadius p j.val bⱼ hb;
      let ρ := r / 2;
      F ⊆ {z | b < z.2} → F.Nonempty →
        ∃ m : ℕ, 2 * R₀ < ((2 : ℝ) ^ m * ρ) ∧ ∀ i : ℕ, i ≤ m →
          (∃ mass : ℝ, IsWholeSpaceCompactCapacity p A b
            ((F ∩ closedAperture ((2 : ℝ) ^ i * ρ))) a mass ∧
            mass ≤ B₀ * ((2 : ℝ) ^ i * ρ) ^ (growthNu n p.val) *
              (intrinsicTime j.val) ^ (-(growthDelta p.val))) := by
  obtain ⟨C, hCpos, hCyl⟩ := Internal.cylinderCapacity hn p h₂ ν Λ ν₁
  let B₀ := max Cstar (3 * C)
  have hB : 0 < B₀ := hC.trans_le (le_max_left _ _)
  refine ⟨B₀, hB, ?_⟩
  intro A _ Θ hΘ a ha R₀ hR₀ b j bⱼ hb hbω hba F r ρ hFb hFne
  let s := intrinsicTime j.val
  obtain ⟨hs, hr, _⟩ := PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j.val bⱼ hb
  have hρ : 0 < ρ := div_pos hr (by norm_num)
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (2 * R₀ / ρ) (by norm_num : (1 : ℝ) < 2)
  refine ⟨m, (div_lt_iff₀ hρ).mp hm, ?_⟩
  have hE : IsCompact (finiteComplementPiece Θ R₀ j) :=
    ((Analysis.isBounded_euclideanBall (n := n) R₀).isCompact_closure.prod
      isCompact_Icc).inter_left hΘ.isClosed_compl
  have hF : IsCompact F := (coreRemainderCover _ hE r).2.1
  have hFstrip (z : Space n × ℝ) (hz : z ∈ F) :
      z.1 ∈ closure (euclideanBall R₀) ∧ z.2 ∈ Icc (-4 * s) (-2 * s) := hz.1.2
  have hFcompl (z : Space n × ℝ) (hz : z ∈ F) : z ∈ Θᶜ := hz.1.1
  have htwoR₀ : 0 < 2 * R₀ := mul_pos (by norm_num) hR₀
  have hinner : ∀ {R : ℝ}, 0 < R → closure (euclideanBall (n := n) R) ⊆ euclideanBall (2 * R) := by
    intro R hR x hx
    rw [PParabolic.Capacity.Internal.Capacity.closure_euclideanBall_source R hR] at hx
    exact (show spatialLength x ≤ R from hx).trans_lt (by linarith only [hR])
  have hb₀ : b < 0 := by
    obtain ⟨z, hz⟩ := hFne
    exact (hFb hz).trans_le ((hFstrip z hz).2.2.trans (by linarith only [hs]))
  have hFfit : F ⊆ euclideanBall (2 * R₀) ×ˢ Ioo b 0 :=
    fun z hz => ⟨hinner hR₀ (hFstrip z hz).1, hFb hz,
      (hFstrip z hz).2.2.trans_lt (by linarith only [hs])⟩
  -- Every aperture cut fits in the same source slab above the prescribed bottom.
  obtain ⟨_, _, _, _, hstab⟩ := exists_compactFiniteHorizonStabilization hn p (Or.inr h₂) h₂
    ν Λ ν₁ a ha b 0 0 hb₀ le_rfl (2 * R₀) htwoR₀
  intro i _
  let R := (2 : ℝ) ^ i * ρ
  have hR : 0 < R := mul_pos (pow_pos (by norm_num) _) hρ
  let K := F ∩ closedAperture R
  have hK : IsCompact K := hF.inter_right (isClosed_closure.prod isClosed_univ)
  have hKb : K ⊆ {z | b < z.2} := inter_subset_left.trans hFb
  obtain ⟨mass, hmW, _⟩ := (hstab A K hK (inter_subset_left.trans hFfit)).2
  refine ⟨mass, hmW, ?_⟩
  change mass ≤ B₀ * R ^ growthNu n p.val * s ^ (-(growthDelta p.val))
  -- Apertures below the dividing radius contain no part of the outer piece.
  by_cases hsmall : R < r
  · have hEmpty : K = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun z hz => ?_
      have hx : z.1 ∈ closure (euclideanBall R) := hz.2.1
      rw [PParabolic.Capacity.Internal.Capacity.closure_euclideanBall_source R hR] at hx
      exact hsmall.not_ge (hz.1.2.trans (show spatialLength z.1 ≤ R from hx))
    obtain ⟨_, d, _, _, hdK, _, hnonneg, μ, _, hμ⟩ := hmW.exists
    rw [hdK, hEmpty, preimage_empty, MeasureTheory.measure_empty] at hμ
    have hmzero := le_antisymm (ENNReal.ofReal_eq_zero.mp hμ) hnonneg
    rw [hmzero]
    exact mul_nonneg (mul_nonneg hB.le (Real.rpow_nonneg hR.le _)) (Real.rpow_nonneg hs.le _)
  -- Invert the intrinsic radius to identify the failed trial and the waiting weight.
  let q := (R ^ p.val / s) ^ growthDelta p.val
  obtain ⟨hq, hqpow, hqmass⟩ := aperture_scale (n := n) p h₂ R s hR hs
  have hrpow (u : ℝ) (hu : 0 < u) :
      intrinsicRadius p j.val u hu ^ p.val = u ^ (p.val - 2) * s := by
    have hbase := mul_nonneg (Real.rpow_nonneg hu.le (p.val - 2)) hs.le
    have hp : (1 / p.val) * p.val = 1 := div_mul_cancel₀ _ p.pos.ne'
    change ((u ^ (p.val - 2) * s) ^ (1 / p.val)) ^ p.val = _
    rw [← Real.rpow_mul hbase, hp, Real.rpow_one]
  have htestRadius : intrinsicRadius p j.val q hq = R := by
    have hqp := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j.val q hq).2.1
    apply (Real.rpow_left_inj hqp.le hR.le p.pos.ne').mp
    rw [hrpow, hqpow]
  have hbq : bⱼ ≤ q := by
    apply (Real.rpow_le_rpow_iff hb.le hq.le (sub_pos.mpr h₂)).mp
    have hpow : bⱼ ^ (p.val - 2) * s ≤ q ^ (p.val - 2) * s := by
      rw [← hrpow bⱼ hb, hqpow]
      exact Real.rpow_le_rpow hr.le (le_of_not_gt hsmall) p.pos.le
    exact le_of_mul_le_mul_right hpow hs
  by_cases hqa : q ≤ a
  · let trial := intrinsicCapacityData p Θ hΘ L hL a ha j q hq hqa
    let d := CapacityDatum.ofBall trial
    have hsub : K ⊆ d.compactSet := by
      intro z hz
      have hx : z.1 ∈ closure (euclideanBall R) := hz.2.1
      change z ∈ Θᶜ ∩ (closure (euclideanBall (intrinsicRadius p j.val q hq)) ×ˢ
        Icc (-4 * s) (-2 * s))
      rw [htestRadius]
      exact ⟨hFcompl z hz.1, hx, (hFstrip z hz.1).2⟩
    have hbound := whole_space_mass_le_ball_datum hn p h₂ ν Λ ν₁ A d trial.radius
      trial.radius_pos rfl K hK hsub b hKb mass hmW
    have hfail := intrinsicTrialFailsAboveSupremum hn p h₂ ν Λ ν₁ A Θ hΘ L Cstar hL hC
      a ha j bⱼ hbω hba q hq hbq hqa
    rw [htestRadius] at hfail
    calc
      mass ≤ Cstar * q * R ^ n := hbound.trans hfail
      _ = Cstar * (R ^ growthNu n p.val * s ^ (-(growthDelta p.val))) := by
        rw [mul_assoc, hqmass]
      _ ≤ B₀ * R ^ growthNu n p.val * s ^ (-(growthDelta p.val)) := by
        rw [mul_assoc B₀]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _)
          (mul_nonneg (Real.rpow_nonneg hR.le _) (Real.rpow_nonneg hs.le _))
  · -- Beyond the height-a trial radius, use the capacity of the full closed slab.
    have haq : a ≤ q := (le_of_not_ge hqa)
    let S : Set (Space n × ℝ) := closure (euclideanBall R) ×ˢ Icc (-4 * s) (-2 * s)
    have hS : IsCompact S :=
      (Analysis.isBounded_euclideanBall (n := n) R).isCompact_closure.prod isCompact_Icc
    have hbot : -5 * s < -4 * s := by linarith only [hs]
    have htop : -4 * s < s - 2 * s := by linarith only [hs]
    have hR₂ : 0 < 2 * R := mul_pos (by norm_num) hR
    have htime : -5 * s < s := by linarith only [hs]
    let d : CapacityDatum n := ⟨exhaustionCylinder n (2 * R) (-5 * s) s hR₂ htime,
      a, S, ha, hS, fun z hz => ⟨hinner hR hz.1, hbot.trans_le hz.2.1,
        hz.2.2.trans_lt (show -2 * s < s by linarith only [hs])⟩⟩
    have hsub : K ⊆ d.compactSet := fun z hz => ⟨hz.2.1, (hFstrip z hz.1).2⟩
    have hbound := whole_space_mass_le_ball_datum hn p h₂ ν Λ ν₁ A d (2 * R) hR₂ rfl
      K hK hsub b hKb mass hmW
    have hcalc := (hCyl A R (2 * s) a (-5 * s) (-4 * s) s hR
      (mul_pos (by norm_num) hs) ha hbot htop d rfl rfl rfl rfl
      (by change S = _; simp only [S, show -4 * s + 2 * s = -2 * s by ring])).1
    have hscale : a ^ (p.val - 2) * s ≤ R ^ p.val := by
      rw [← hqpow]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow ha.le haq (sub_pos.mpr h₂).le) hs.le
    have henergy := aperture_slab_energy n p a R s ha hR hscale
    calc
      mass ≤ C * (a * R ^ n + a ^ (p.val - 1) * (2 * s) * R ^ ((n : ℝ) - p.val)) :=
        hbound.trans hcalc
      _ ≤ C * (3 * (a * R ^ n)) := mul_le_mul_of_nonneg_left henergy hCpos.le
      _ ≤ (3 * C) * (q * R ^ n) := by
        rw [mul_comm (3 : ℝ) C, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right haq (pow_nonneg hR.le _)) (by norm_num)) hCpos.le
      _ ≤ B₀ * R ^ growthNu n p.val * s ^ (-(growthDelta p.val)) := by
        rw [hqmass, mul_assoc B₀]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _)
          (mul_nonneg (Real.rpow_nonneg hR.le _) (Real.rpow_nonneg hs.le _))

set_option linter.unusedVariables false in
/-- One compact enlargement preserves every selected aperture bound up to a factor of two. -/
theorem exists_simultaneousOuterApertures {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (h₂ : 2 < p.val) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (B₀ : ℝ) (hB₀ : 0 < B₀)
    (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ) (L Cstar : ℝ) (hL : 4 < L) (hC : 0 < Cstar)
    (a : ℝ) (ha : 0 < a) (R₀ : ℝ) (hR₀ : 0 < R₀) (b : ℝ) (j : {j : ℕ // 0 < j})
    (bⱼ : ℝ) (hb : 0 < bⱼ)
    (hbω : intrinsicWienerTerm hn p (Or.inr h₂) ν Λ ν₁ A Θ hΘ L Cstar hL hC a ha j < bⱼ)
    (hba : bⱼ < a) (m : ℕ) :
    let F := outerPiece (finiteComplementPiece Θ R₀ j) (intrinsicRadius p j.val bⱼ hb);
    let r := intrinsicRadius p j.val bⱼ hb;
    let ρ := r / 2;
    F ⊆ {z | b < z.2} → 2 * R₀ < ((2 : ℝ) ^ m * ρ) →
      (∀ i : ℕ, i ≤ m → (∃ mass : ℝ, IsWholeSpaceCompactCapacity p A b
        ((F ∩ closedAperture ((2 : ℝ) ^ i * ρ))) a mass ∧
        mass ≤ B₀ * ((2 : ℝ) ^ i * ρ) ^ (growthNu n p.val) *
          (intrinsicTime j.val) ^ (-(growthDelta p.val)))) →
      ∃ (ε : ℝ), 0 < ε ∧ let Fplus := obstacleNeighborhood ε F;
        IsCompact Fplus ∧ Fplus ⊆ {z | b < z.2} ∧ F ⊆ interior Fplus ∧
        (Fplus ⊆ (euclideanBall (3 * R₀) \ euclideanBall (r / 2)) ×ˢ enlargedBand (j.val : ℤ)) ∧
        Fplus ⊆ euclideanBall ((2 : ℝ) ^ m * ρ) ×ˢ univ ∧
        (∀ i : ℕ, i ≤ m → (∃ mass : ℝ, IsWholeSpaceCompactCapacity p A b
          ((Fplus ∩ closedAperture ((2 : ℝ) ^ i * ρ))) a mass ∧
          mass ≤ 2 * B₀ * ((2 : ℝ) ^ i * ρ) ^ (growthNu n p.val) *
            (intrinsicTime j.val) ^ (-(growthDelta p.val)))) := by
  intro F r ρ hFb hm hbound
  let s := intrinsicTime j.val
  let R (i : ℕ) := (2 : ℝ) ^ i * ρ
  let weight (i : ℕ) := B₀ * R i ^ growthNu n p.val * s ^ (-(growthDelta p.val))
  obtain ⟨hs, hr, _⟩ :=
    PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j.val bⱼ hb
  have hρ : 0 < ρ := div_pos hr (by norm_num)
  have hR (i : ℕ) : 0 < R i := mul_pos (pow_pos (by norm_num) _) hρ
  have hweight (i : ℕ) : 0 < weight i :=
    mul_pos (mul_pos hB₀ (Real.rpow_pos_of_pos (hR i) _)) (Real.rpow_pos_of_pos hs _)
  have hdouble (i : ℕ) :
      2 * weight i = 2 * B₀ * R i ^ growthNu n p.val * s ^ (-(growthDelta p.val)) := by
    simp only [weight, mul_assoc]
  let H := Analysis.Internal.Comparison.spaceTimeEuclideanHomeomorph n
  by_cases hFempty : F = ∅
  · have hplus : obstacleNeighborhood 1 F = ∅ := by
      change H ⁻¹' Metric.cthickening 1 (H '' F) = ∅
      rw [hFempty, image_empty, Metric.cthickening_empty, preimage_empty]
    refine ⟨1, zero_lt_one, ?_⟩
    dsimp only
    rw [hplus]
    refine ⟨isCompact_empty, empty_subset _, by simp [hFempty],
      empty_subset _, empty_subset _, fun i hi => ?_⟩
    obtain ⟨mass, hmass, hle⟩ := hbound i hi
    have hle' : mass ≤ weight i := hle
    refine ⟨mass, by simpa only [hFempty] using hmass, ?_⟩
    rw [← hdouble, two_mul]
    exact hle'.trans (le_add_of_nonneg_right (hweight i).le)

  -- Fit the original piece inside open sets with a strict margin at each boundary.
  have hE : IsCompact (finiteComplementPiece Θ R₀ j) :=
    ((Analysis.isBounded_euclideanBall (n := n) R₀).isCompact_closure.prod
      isCompact_Icc).inter_left hΘ.isClosed_compl
  have hF : IsCompact F := (coreRemainderCover _ hE r).2.1
  let shell := euclideanBall (n := n) (3 * R₀) ∩ {x | ρ < spatialLength x}
  let band := Ioo (-9 * s / 2) (-3 * s / 2)
  let U := ({z : Space n × ℝ | b < z.2} ∩ (shell ×ˢ band)) ∩
    (euclideanBall (R m) ×ˢ (univ : Set ℝ))
  have hU : IsOpen U :=
    ((isOpen_lt continuous_const continuous_snd).inter
      (((Analysis.isOpen_euclideanBall _).inter
        (isOpen_lt continuous_const Analysis.continuous_spatialLength)).prod isOpen_Ioo)).inter
      ((Analysis.isOpen_euclideanBall _).prod isOpen_univ)
  have hFU : F ⊆ U := by
    intro z hz
    have hx : z.1 ∈ closure (euclideanBall R₀) := hz.1.2.1
    rw [PParabolic.Capacity.Internal.Capacity.closure_euclideanBall_source R₀ hR₀] at hx
    have hx' : spatialLength z.1 ≤ R₀ := hx
    have ht : z.2 ∈ Icc (-4 * s) (-2 * s) := hz.1.2.2
    have hrad : r ≤ spatialLength z.1 := hz.2
    have hρr : ρ < r := half_lt_self hr
    refine ⟨⟨hFb hz, ⟨⟨hx'.trans_lt ?_, hρr.trans_le hrad⟩, ?_⟩⟩,
      ⟨hx'.trans_lt ?_, mem_univ _⟩⟩
    · linarith only [hR₀]
    · exact ⟨(show -9 * s / 2 < -4 * s by linarith only [hs]).trans_le ht.1,
        ht.2.trans_lt (show -2 * s < -3 * s / 2 by linarith only [hs])⟩
    · exact (show R₀ ≤ 2 * R₀ by linarith only [hR₀]).trans_lt hm
  have hHF : IsCompact (H '' F) := hF.image H.continuous
  obtain ⟨δ, hδ, hδfit⟩ := hHF.exists_cthickening_subset_open
    (H.isOpenMap U hU) (image_mono hFU)
  have hband : band ⊆ enlargedBand (j.val : ℤ) := by
    have hclock : dyadicTime (j.val : ℤ) = s := by
      simp only [s, dyadicTime, intrinsicTime, Int.cast_natCast, Real.rpow_neg (by norm_num :
        (0 : ℝ) ≤ 2), Real.rpow_natCast, inv_pow]
    rw [enlargedBand_eq, hclock]
    exact Ioo_subset_Icc_self

  -- Each continuity bound allows a positive tolerance equal to the original bound.
  have hnear (i : ℕ) (hi : i ≤ m) :
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∃ mass : ℝ,
        IsWholeSpaceCompactCapacity p A b (obstacleNeighborhood ε F ∩ closedAperture (R i))
          a mass ∧ mass ≤ 2 * weight i := by
    let K := F ∩ closedAperture (R i)
    let Kε (ε : ℝ) := obstacleNeighborhood ε F ∩ closedAperture (R i)
    let capW := fun C : Set (Space n × ℝ) =>
      sInf {c : ℝ | ∃ (d : CapacityDatum n) (D : ℝ) (hD : 0 < D),
        d.domain = ReferenceDomain.ofBall D hD ∧ d.height = a ∧ d.compactSet = C ∧
          c = parabolicCapacity hn p (Or.inr h₂) ν Λ ν₁ A d}
    obtain ⟨mass, hmass, hle⟩ := hbound i hi
    have hK : IsCompact K := hF.inter_right (isClosed_closure.prod isClosed_univ)
    have hmassEq : mass = capW K :=
      (wholeSpaceCompactCapacityInfimum hn p (Or.inr h₂) ν Λ ν₁ A h₂ K hK a ha b
        (inter_subset_left.trans hFb) mass hmass).2
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hlim, _, hrealize⟩ :=
      outerApertureCapacityTendsto hn p h₂ ν Λ ν₁ A a ha F hF (R i) (hR i) b hFb
    change Tendsto (fun ε => capW (Kε ε)) (𝓝[>] (0 : ℝ)) (𝓝 (capW K)) at hlim
    have hlt : capW K < 2 * weight i := by
      rw [← hmassEq, two_mul]
      exact hle.trans_lt (lt_add_of_pos_right _ (hweight i))
    filter_upwards [hlim.eventually_lt_const hlt, hrealize] with ε hε hrealizeε
    exact ⟨capW (Kε ε), hrealizeε.1, hε.le⟩

  have hall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ i : ℕ, i ∈ Iic m → ∃ mass : ℝ,
      IsWholeSpaceCompactCapacity p A b (obstacleNeighborhood ε F ∩ closedAperture (R i))
        a mass ∧ mass ≤ 2 * weight i :=
    (eventually_all_finite (finite_Iic m)).2 hnear
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < δ :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hδ)
  have hfilter : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨ε, hεpos, hεδ, hεbounds⟩ :=
    @Eventually.exists _ _ _ hfilter (hpos.and (hsmall.and hall))
  have hfit : obstacleNeighborhood ε F ⊆ U := by
    intro z hz
    obtain ⟨y, hy, heq⟩ := hδfit (Metric.cthickening_mono hεδ.le (H '' F) hz)
    exact H.injective heq ▸ hy
  have hthick : F ⊆ H ⁻¹' Metric.thickening ε (H '' F) := fun z hz =>
    Metric.self_subset_thickening hεpos (H '' F) (mem_image_of_mem H hz)
  have hinterior : F ⊆ interior (obstacleNeighborhood ε F) :=
    hthick.trans
      (interior_maximal (preimage_mono (Metric.thickening_subset_cthickening ε (H '' F)))
        (Metric.isOpen_thickening.preimage H.continuous))
  refine ⟨ε, hεpos, H.isCompact_preimage.mpr (hHF.cthickening (r := ε)),
    fun z hz => (hfit hz).1.1, hinterior, ?_, fun z hz => (hfit hz).2, ?_⟩
  · intro z hz
    have h := (hfit hz).1.2
    have hrad : ρ < spatialLength z.1 := h.1.2
    exact ⟨⟨h.1.1, hrad.not_gt⟩, hband h.2⟩
  · intro i hi
    rw [← hdouble]
    exact hεbounds i hi

set_option linter.unusedVariables false in
/-- The shared dyadic aperture bounds imply the outer growth estimate at every positive radius. -/
theorem outerAllRadiusCapacity {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (h₂ : 2 < p.val)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (B₀ : ℝ) (hB₀ : 0 < B₀)
    (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ) (L Cstar : ℝ) (hL : 4 < L) (hC : 0 < Cstar)
    (a : ℝ) (ha : 0 < a) (R₀ : ℝ) (hR₀ : 0 < R₀) (b : ℝ) (j : {j : ℕ // 0 < j})
    (bⱼ : ℝ) (hb : 0 < bⱼ)
    (hbω : intrinsicWienerTerm hn p (Or.inr h₂) ν Λ ν₁ A Θ hΘ L Cstar hL hC a ha j < bⱼ)
    (hba : bⱼ < a) (m : ℕ) (Fplus : Set (Space n × ℝ)) (hFplus : IsCompact Fplus) :
    let F := outerPiece (finiteComplementPiece Θ R₀ j) (intrinsicRadius p j.val bⱼ hb);
    let r := intrinsicRadius p j.val bⱼ hb;
    let ρ := r / 2;
    Fplus ⊆ {z | b < z.2} →
      (Fplus ⊆ (euclideanBall (3 * R₀) \ euclideanBall (r / 2)) ×ˢ enlargedBand (j.val : ℤ)) →
      Fplus ⊆ euclideanBall ((2 : ℝ) ^ m * ρ) ×ˢ univ →
      (∀ i : ℕ, i ≤ m → (∃ mass : ℝ, IsWholeSpaceCompactCapacity p A b
        ((Fplus ∩ closedAperture ((2 : ℝ) ^ i * ρ))) a mass ∧
        mass ≤ 2 * B₀ * ((2 : ℝ) ^ i * ρ) ^ (growthNu n p.val) *
          (intrinsicTime j.val) ^ (-(growthDelta p.val)))) →
      ∀ R : ℝ, 0 < R → (∃ mass : ℝ, IsWholeSpaceCompactCapacity p A b
        ((Fplus ∩ closedAperture R)) a mass ∧
        mass ≤ (2 : ℝ) ^ ((growthNu n p.val) + 1) * B₀ * R ^ (growthNu n p.val) *
          (intrinsicTime j.val) ^ (-(growthDelta p.val))) := by
  classical
  intro _ r ρ hbottom hshell hterminal hbound R hR
  let D (i : ℕ) := (2 : ℝ) ^ i * ρ
  let α := growthNu n p.val
  let timeWeight := (intrinsicTime j.val) ^ (-(growthDelta p.val))
  let K := Fplus ∩ closedAperture R
  change ∃ mass : ℝ, IsWholeSpaceCompactCapacity p A b K a mass ∧
    mass ≤ (2 : ℝ) ^ (α + 1) * B₀ * R ^ α * timeWeight
  obtain ⟨hs, hr, _⟩ :=
    PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j.val bⱼ hb
  have hρ : 0 < ρ := div_pos hr (by norm_num)
  have hD (i : ℕ) : 0 < D i := mul_pos (pow_pos (by norm_num) _) hρ
  have hα : 0 ≤ α := by
    change 0 ≤ growthNu n p.val
    rw [(growth_parameters_and_norm n p.val h₂).1]
    exact add_nonneg (Nat.cast_nonneg _) (div_nonneg p.pos.le (sub_pos.mpr h₂).le)
  have htime : 0 ≤ timeWeight := Real.rpow_nonneg hs.le _
  have hK : IsCompact K := hFplus.inter_right (isClosed_closure.prod isClosed_univ)
  have hKb : K ⊆ {z | b < z.2} := inter_subset_left.trans hbottom
  obtain ⟨S, hS, T, hbT, hfit⟩ := compact_subset_source_slab K hK b hKb
  obtain ⟨_, _, _, _, hstab⟩ := exists_compactFiniteHorizonStabilization hn p (Or.inr h₂) h₂
    ν Λ ν₁ a ha b T T hbT le_rfl S hS
  obtain ⟨mass, hmW, _⟩ := (hstab A K hK hfit).2
  refine ⟨mass, hmW, ?_⟩
  -- Below ρ the closed aperture lies in the excluded open ball.
  by_cases hsmall : R < ρ
  · have hEmpty : K = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun z hz => ?_
      have hx : z.1 ∈ closure (euclideanBall R) := hz.2.1
      rw [PParabolic.Capacity.Internal.Capacity.closure_euclideanBall_source R hR] at hx
      exact (hshell hz.1).1.2 ((show spatialLength z.1 ≤ R from hx).trans_lt hsmall)
    obtain ⟨_, d, _, _, hdK, _, hnonneg, μ, _, hμ⟩ := hmW.exists
    rw [hdK, hEmpty, preimage_empty, MeasureTheory.measure_empty] at hμ
    rw [le_antisymm (ENNReal.ofReal_eq_zero.mp hμ) hnonneg]
    exact mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      hB₀.le) (Real.rpow_nonneg hR.le _)) htime

  -- Choose a containing listed aperture whose radius is at most twice R.
  have hcover : ∃ i : ℕ, i ≤ m ∧ K ⊆ Fplus ∩ closedAperture (D i) ∧ D i ≤ 2 * R := by
    by_cases hlast : D m ≤ R
    · exact ⟨m, le_rfl, fun z hz => ⟨hz.1, subset_closure (hterminal hz.1).1, mem_univ _⟩,
        hlast.trans (by linarith only [hR])⟩
    have hex : ∃ i : ℕ, R ≤ D i := ⟨m, le_of_not_ge hlast⟩
    let i := Nat.find hex
    have hi : R ≤ D i := Nat.find_spec hex
    refine ⟨i, Nat.find_min' hex (le_of_not_ge hlast),
      inter_subset_inter_right _ (prod_mono (closure_mono fun x hx =>
        (show spatialLength x < R from hx).trans_le hi) subset_rfl), ?_⟩
    cases hiIndex : i with
    | zero =>
        have hfirst : D 0 ≤ R := by simpa only [D, pow_zero, one_mul] using le_of_not_gt hsmall
        linarith only [hfirst, hR]
    | succ k =>
        have hk : k < i := by omega
        have hprev : D k < R := lt_of_not_ge (Nat.find_min hex hk)
        have hstep : D (k + 1) = 2 * D k := by
          dsimp only [D]
          rw [pow_succ]
          ring
        rw [hstep]
        linarith only [hprev]
  obtain ⟨i, hi, hsub, hdouble⟩ := hcover
  obtain ⟨massᵢ, hmᵢ, hleᵢ⟩ := hbound i hi
  change massᵢ ≤ 2 * B₀ * D i ^ α * timeWeight at hleᵢ
  obtain ⟨Sref, ⟨d, hdom, _, hdK, hda, hmassᵢ⟩, hSref⟩ :=
    (hmᵢ.and (eventually_gt_atTop (0 : ℝ))).exists
  have hdomain : d.domain = ReferenceDomain.ofBall Sref hSref := by
    suffices ∀ D₁ D₂ : ReferenceDomain n, D₁.carrier = D₂.carrier → D₁ = D₂ from
      this _ _ hdom
    intro D₁ D₂ heq
    cases D₁
    cases D₂
    cases heq
    rfl
  have hcompare : mass ≤ parabolicCapacity hn p (Or.inr h₂) ν Λ ν₁ A d :=
    whole_space_mass_le_ball_datum hn p h₂ ν Λ ν₁ A d Sref hSref hdomain K hK
      (hdK.symm ▸ hsub) b hKb mass (hda.symm ▸ hmW)
  have hmassEq :=
    hmassᵢ.mass_eq (parabolicCapacityFormula hn p (Or.inr h₂) ν Λ ν₁ A d).1
  calc
    mass ≤ massᵢ := hmassEq ▸ hcompare
    _ ≤ 2 * B₀ * D i ^ α * timeWeight := hleᵢ
    _ ≤ 2 * B₀ * (2 * R) ^ α * timeWeight :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hD i).le hdouble hα)
          (mul_nonneg (by norm_num) hB₀.le)) htime
    _ = (2 : ℝ) ^ (α + 1) * B₀ * R ^ α * timeWeight := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hR.le,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
      ring

set_option linter.unusedVariables false in
/-- One compact enlargement of the outer piece satisfies the capacity bound at every aperture. -/
theorem exists_outerGrowthNeighborhood {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (h₂ : 2 < p.val)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (L Cstar : ℝ) (hL : 4 < L) (hC : 0 < Cstar) :
    ∃ (B₀ C : ℝ), 0 < B₀ ∧ 0 < C ∧ ∀ (A : StructureOperator n)
      [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
      (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ) (a : ℝ) (ha : 0 < a)
      (R₀ : ℝ) (hR₀ : 0 < R₀) (b : ℝ) (j : {j : ℕ // 0 < j}) (bⱼ : ℝ) (hb : 0 < bⱼ)
      (hbω : intrinsicWienerTerm hn p (Or.inr h₂) ν Λ ν₁ A Θ hΘ L Cstar hL hC a ha j < bⱼ)
      (hba : bⱼ < a),
      let F := outerPiece (finiteComplementPiece Θ R₀ j) (intrinsicRadius p j.val bⱼ hb);
      let r := intrinsicRadius p j.val bⱼ hb;
      let ρ := r / 2;
      F ⊆ {z | b < z.2} → ∃ (ε : ℝ), 0 < ε ∧ let Fplus := obstacleNeighborhood ε F;
        IsCompact Fplus ∧ Fplus ⊆ {z | b < z.2} ∧ F ⊆ interior Fplus ∧
        (Fplus ⊆ (euclideanBall (3 * R₀) \ euclideanBall (r / 2)) ×ˢ enlargedBand (j.val : ℤ)) ∧
        ∀ R : ℝ, 0 < R → (∃ mass : ℝ, IsWholeSpaceCompactCapacity p A b
          ((Fplus ∩ closedAperture R)) a mass ∧ mass ≤ C * B₀ * R ^ (growthNu n p.val) *
            (intrinsicTime j.val) ^ (-(growthDelta p.val))) := by
  obtain ⟨B₀, hB₀, hapertures⟩ := exists_outerApertureCapacity hn p h₂ ν Λ ν₁ L Cstar hL hC
  let C := (2 : ℝ) ^ (growthNu n p.val + 1)
  have hCpos : 0 < C := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨B₀, C, hB₀, hCpos, ?_⟩
  intro A _ Θ hΘ a ha R₀ hR₀ b j bⱼ hb hbω hba F r ρ hFb
  by_cases hF : F.Nonempty
  · obtain ⟨m, hm, hbound⟩ := hapertures A Θ hΘ a ha R₀ hR₀ b j bⱼ hb hbω hba hFb hF
    obtain ⟨ε, hε, hcompact, hbottom, hinterior, hshell, hterminal, hprofile⟩ :=
      exists_simultaneousOuterApertures hn p h₂ ν Λ ν₁ A B₀ hB₀ Θ hΘ L Cstar hL hC
        a ha R₀ hR₀ b j bⱼ hb hbω hba m hFb hm hbound
    exact ⟨ε, hε, hcompact, hbottom, hinterior, hshell,
      outerAllRadiusCapacity hn p h₂ ν Λ ν₁ A B₀ hB₀ Θ hΘ L Cstar hL hC a ha R₀ hR₀ b j bⱼ
        hb hbω hba m (obstacleNeighborhood ε F) hcompact hbottom hshell hterminal hprofile⟩
  · have hEmpty : F = ∅ := Set.not_nonempty_iff_eq_empty.mp hF
    let H := Analysis.Internal.Comparison.spaceTimeEuclideanHomeomorph n
    have hplus : obstacleNeighborhood 1 F = ∅ := by
      change H ⁻¹' Metric.cthickening 1 (H '' F) = ∅
      rw [hEmpty, image_empty, Metric.cthickening_empty, preimage_empty]
    -- The empty compact has zero stabilized mass at the prescribed bottom.
    obtain ⟨_, _, _, _, hstab⟩ := exists_compactFiniteHorizonStabilization hn p (Or.inr h₂) h₂
      ν Λ ν₁ a ha b (b + 1) (b + 1) (lt_add_one b) le_rfl 1 zero_lt_one
    obtain ⟨mass, hmass, _⟩ := (hstab A ∅ isCompact_empty (empty_subset _)).2
    obtain ⟨_, d, _, _, hdK, _, hnonneg, μ, _, hμ⟩ := hmass.exists
    rw [hdK, preimage_empty, MeasureTheory.measure_empty] at hμ
    have hzero : mass = 0 := le_antisymm (ENNReal.ofReal_eq_zero.mp hμ) hnonneg
    refine ⟨1, zero_lt_one, ?_⟩
    dsimp only
    rw [hplus]
    refine ⟨isCompact_empty, empty_subset _, by rw [hEmpty]; exact empty_subset _, empty_subset _, ?_⟩
    intro R hR
    rw [empty_inter]
    refine ⟨mass, hmass, ?_⟩
    rw [hzero]
    have hs := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j.val bⱼ hb).1
    exact mul_nonneg (mul_nonneg (mul_nonneg hCpos.le hB₀.le) (Real.rpow_nonneg hR.le _))
      (Real.rpow_nonneg hs.le _)

end PParabolic.Coefficient.Internal
