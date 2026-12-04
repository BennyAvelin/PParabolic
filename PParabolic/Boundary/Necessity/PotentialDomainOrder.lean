/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.HeightComparisonForwardAdmissibility
public import PParabolic.Capacity.Infrastructure.Necessity.HorizonFamilyMass
public import PParabolic.Capacity.WholeSpace.WholeSpaceFamilyExistence
public import PParabolic.Boundary.Necessity.PotentialWienerDefinitions
public import PParabolic.Boundary.Necessity.UpperMainCumulativeWitness
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set Wiener Wiener.Comparison Wiener.Sufficiency
namespace Wiener.Necessity

private theorem superparabolic_restrict_open {n : ℕ} {p : PParabolic.Exponent}
    {U V : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → EReal}
    (hv : PParabolic.IsSuperparabolic p U v) (hV : IsOpen V) (hVU : V ⊆ U) :
    PParabolic.IsSuperparabolic p V v := by
  refine ⟨hv.1.mono hVU, fun z hz => hv.2.1 z (hVU hz), ?_, ?_⟩
  · intro z hz
    apply mem_closure_iff.mpr
    intro N hN hzN
    obtain ⟨y, hyNG⟩ := mem_closure_iff.mp (hv.2.2.1 (hVU hz))
      (N ∩ V) (hN.inter hV) ⟨hzN, hz⟩
    exact ⟨y, ⟨hyNG.1.1, ⟨hyNG.1.2, hyNG.2.2⟩⟩⟩
  · intro a b s t hab hst hbox h hcont hpara hbd z hz
    exact hv.2.2.2 a b s t hab hst (hbox.trans hVU) h hcont hpara hbd z hz

/-- Restriction preserves every admissible majorant. -/
private theorem pointwise_majorant_restriction {n : ℕ} (p : PParabolic.Exponent)
    (U V : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (hUV : U ⊆ V)
    (ψ : PParabolic.Space n × ℝ → ℝ) :
    PParabolic.Supersolutions.Comparison.pointwiseMajorants p V ψ ⊆ PParabolic.Supersolutions.Comparison.pointwiseMajorants p U ψ := by
  intro v hv
  exact ⟨superparabolic_restrict_open hv.1 hU hUV, fun z hz => hv.2 z (hUV hz)⟩

/-- Local raw order passes to lower regularization on nested open sets. -/
private theorem lower_regularization_local_order {n : ℕ}
    (U V : Set (PParabolic.Space n × ℝ)) (hUV : U ⊆ V)
    (f g : PParabolic.Space n × ℝ → EReal) (hfg : ∀ z ∈ U, f z ≤ g z) :
    ∀ z, PParabolic.Analysis.Comparison.lowerRegularization U f z ≤ PParabolic.Analysis.Comparison.lowerRegularization V g z := by
  intro z
  unfold PParabolic.Analysis.Comparison.lowerRegularization
  apply iSup_le
  intro r
  refine le_iSup_of_le ⟨r.val,r.property.1,r.property.2.trans hUV⟩ ?_
  unfold PParabolic.Analysis.Internal.Comparison.ballInfimum
  exact iInf_mono fun y => hfg y.val (r.property.2 y.property)

/-- Restriction of majorants orders reductions and their regularizations. -/
private theorem reduction_domain_obstacle_order {n : ℕ} (p : PParabolic.Exponent)
    (U V : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (hUV : U ⊆ V)
    (ψ φ : PParabolic.Space n × ℝ → ℝ) (hψφ : ∀ z ∈ U, ψ z ≤ φ z) :
    (∀ z ∈ U, PParabolic.Supersolutions.Comparison.pointwiseReduction p U ψ z ≤ PParabolic.Supersolutions.Comparison.pointwiseReduction p V φ z) ∧
    (∀ z, PParabolic.Analysis.Comparison.lowerRegularization U (PParabolic.Supersolutions.Comparison.pointwiseReduction p U ψ) z ≤
      PParabolic.Analysis.Comparison.lowerRegularization V (PParabolic.Supersolutions.Comparison.pointwiseReduction p V φ) z) := by
  have hraw : ∀ z ∈ U, PParabolic.Supersolutions.Comparison.pointwiseReduction p U ψ z ≤ PParabolic.Supersolutions.Comparison.pointwiseReduction p V φ z := by
    intro z hz
    unfold PParabolic.Supersolutions.Comparison.pointwiseReduction
    apply le_iInf
    intro v
    have hv : v.val ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p U ψ := by
      refine ⟨superparabolic_restrict_open v.property.1 hU hUV, ?_⟩
      intro y hy
      exact ⟨(v.property.2 y (hUV hy)).1,
        (EReal.coe_le_coe_iff.mpr (hψφ y hy)).trans (v.property.2 y (hUV hy)).2⟩
    exact iInf_le (fun w : PParabolic.Supersolutions.Comparison.pointwiseMajorants p U ψ => w.val z) ⟨v.val,hv⟩
  refine ⟨hraw, ?_⟩
  intro z
  unfold PParabolic.Analysis.Comparison.lowerRegularization
  apply iSup_le
  intro r
  refine le_iSup_of_le ⟨r.val,r.property.1,r.property.2.trans hUV⟩ ?_
  unfold PParabolic.Analysis.Internal.Comparison.ballInfimum
  exact iInf_mono fun y => hraw y.val (r.property.2 y.property)

/-- Majorant restriction and raw order for the same obstacle. -/
private theorem pointwise_reduction_restriction {n : ℕ} (p : PParabolic.Exponent)
    (U V : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (hUV : U ⊆ V)
    (ψ : PParabolic.Space n × ℝ → ℝ) :
    PParabolic.Supersolutions.Comparison.pointwiseMajorants p V ψ ⊆ PParabolic.Supersolutions.Comparison.pointwiseMajorants p U ψ ∧
    ∀ z ∈ U, PParabolic.Supersolutions.Comparison.pointwiseReduction p U ψ z ≤ PParabolic.Supersolutions.Comparison.pointwiseReduction p V ψ z := by
  exact ⟨pointwise_majorant_restriction p U V hU hUV ψ,
    (reduction_domain_obstacle_order p U V hU hUV ψ ψ (fun _ _ => le_rfl)).1⟩

/-- Compact potentials increase with obstacle set, height, and spatial domain. -/
private theorem compact_potential_domain_order {n : ℕ} (p : PParabolic.Exponent)
    (d₁ d₂ : PParabolic.CapacityDatum n) (hK : d₁.compactSet ⊆ d₂.compactSet)
    (ha : d₁.height ≤ d₂.height) (hb : d₂.bottom ≤ d₁.bottom)
    (hR : d₁.radius ≤ d₂.radius) (z : PParabolic.Capacity.cylinder d₁)
    (hz₂ : z.val ∈ PParabolic.Capacity.cylinder d₂) :
    PParabolic.capacitaryPotential p d₁ z ≤ PParabolic.capacitaryPotential p d₂ ⟨z.val,hz₂⟩ := by
  have hU : IsOpen (PParabolic.Capacity.continuation d₁) :=
    (PParabolic.Analysis.isOpen_euclideanBall d₁.radius).prod isOpen_Ioi
  have hUV : PParabolic.Capacity.continuation d₁ ⊆ PParabolic.Capacity.continuation d₂ := by
    intro y hy
    exact ⟨lt_of_lt_of_le hy.1 hR, hb.trans_lt hy.2⟩
  have hψ : ∀ y ∈ PParabolic.Capacity.continuation d₁, PParabolic.Capacity.obstacle d₁ y ≤ PParabolic.Capacity.obstacle d₂ y := by
    intro y _
    by_cases h₁ : y ∈ d₁.compactSet
    · have h₂ := hK h₁
      simpa [PParabolic.Capacity.obstacle,h₁,h₂] using ha
    · by_cases h₂ : y ∈ d₂.compactSet
      · simpa [PParabolic.Capacity.obstacle,h₁,h₂] using d₂.height_pos.le
      · simp [PParabolic.Capacity.obstacle,h₁,h₂]
  exact (reduction_domain_obstacle_order p _ _ hU hUV _ _ hψ).2 z.val

/-- The same domain comparison for the finite real-valued representatives. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.compact_potential_domain_order_toReal {n : ℕ} (p : PParabolic.Exponent)
    (d₁ d₂ : PParabolic.CapacityDatum n) (hK : d₁.compactSet ⊆ d₂.compactSet)
    (ha : d₁.height ≤ d₂.height) (hb : d₂.bottom ≤ d₁.bottom)
    (hR : d₁.radius ≤ d₂.radius) (z : PParabolic.Capacity.cylinder d₁)
    (hz₂ : z.val ∈ PParabolic.Capacity.cylinder d₂) :
    (PParabolic.capacitaryPotential p d₁ z).toReal ≤ (PParabolic.capacitaryPotential p d₂ ⟨z.val,hz₂⟩).toReal := by
  have hle := Wiener.Necessity.compact_potential_domain_order p d₁ d₂ hK ha hb hR z hz₂
  have hb₁ := (PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_bounds p d₁).2.2.2.2 z
  have hb₂ := (PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_bounds p d₂).2.2.2.2 ⟨z.val,hz₂⟩
  exact EReal.toReal_le_toReal hle
    (ne_of_gt ((EReal.bot_lt_coe 0).trans_le hb₁.1))
    (ne_top_of_le_ne_top (EReal.coe_ne_top d₂.height) hb₂.2)

/-- Local regularization order and its finite compact-potential conversion. -/
private theorem potential_regularization_restriction_source {n : ℕ} :
    (∀ (U V : Set (PParabolic.Space n × ℝ)), U ⊆ V →
      ∀ (f g : PParabolic.Space n × ℝ → EReal), (∀ z ∈ U, f z ≤ g z) →
      ∀ z, PParabolic.Analysis.Comparison.lowerRegularization U f z ≤ PParabolic.Analysis.Comparison.lowerRegularization V g z) ∧
    ∀ (p : PParabolic.Exponent) (d₁ d₂ : PParabolic.CapacityDatum n),
      d₁.compactSet ⊆ d₂.compactSet → d₁.height ≤ d₂.height →
      d₂.bottom ≤ d₁.bottom → d₁.radius ≤ d₂.radius →
      ∀ (z : PParabolic.Capacity.cylinder d₁) (hz₂ : z.val ∈ PParabolic.Capacity.cylinder d₂),
        (PParabolic.capacitaryPotential p d₁ z).toReal ≤ (PParabolic.capacitaryPotential p d₂ ⟨z.val,hz₂⟩).toReal := by
  constructor
  · exact lower_regularization_local_order
  · exact PParabolic.Boundary.Internal.Necessity.compact_potential_domain_order_toReal

/-- A finite potential is bounded by a whole-space horizon family with the same start. -/
private theorem compact_potential_le_whole_space_same_start {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (d : PParabolic.CapacityDatum n)
    (F : PParabolic.Capacity.Necessity.WholeSpaceCompactHorizonFamily hn p d.compactSet d.height d.isCompact d.height_pos)
    (hb : d.bottom = F.sourceStart) (H : ℝ) (z : PParabolic.Capacity.cylinder d)
    (hzH : z.val.2 ≤ H) :
    PParabolic.capacitaryPotential p.val d z ≤ (F.potential H z.val : EReal) := by
  let T := max H d.top + 1
  have hKT : ∀ y ∈ d.compactSet, y.2 < T := by
    intro y hy
    have hh := (d.subset hy).2.2
    dsimp [T]
    linarith [le_max_right H d.top]
  obtain ⟨R₀,hR₀⟩ := F.finite_horizon_stabilization T hKT
  let R := max R₀ d.radius + 1
  have hR : 0 < R := by dsimp [R]; linarith [le_max_right R₀ d.radius,d.radius_pos]
  have hRR : d.radius ≤ R := by dsimp [R]; linarith [le_max_right R₀ d.radius]
  have hR₀R : R₀ ≤ R := by dsimp [R]; linarith [le_max_left R₀ d.radius]
  have hbT : d.bottom < T+1 := by
    dsimp [T]
    linarith [d.bottom_lt_top,le_max_right H d.top]
  let e : PParabolic.CapacityDatum n :=
    ⟨R,d.bottom,T+1,d.height,d.compactSet,hR,hbT,d.height_pos,d.isCompact,
      by intro y hy; have hh := d.subset hy
         exact ⟨lt_of_lt_of_le hh.1 hRR,hh.2.1,by dsimp [T]; linarith [hh.2.2,le_max_right H d.top]⟩⟩
  have hz : z.val ∈ PParabolic.Capacity.cylinder e := by
    exact ⟨lt_of_lt_of_le z.property.1 hRR,z.property.2.1,
      by dsimp [e,T]; linarith [z.property.2.2,le_max_right H d.top]⟩
  have he := compact_potential_domain_order p.val d e (Subset.rfl) le_rfl le_rfl hRR z hz
  have hzT : z.val.2 ≤ T := by dsimp [T]; linarith [hzH,le_max_left H d.top]
  have hHT : H ≤ T := by dsimp [T]; linarith [le_max_left H d.top]
  have heq := ((hR₀ e rfl rfl hb hR₀R (by dsimp [e]; linarith)).1 z.val hzT).2
    (by simpa [hb] using z.property.2.1) (lt_of_lt_of_le z.property.1 hRR)
  have hcompat := F.horizon_compatibility H T hHT z.val hzH
  have hbound := (PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_bounds p.val e).2.2.2.2 ⟨z.val,hz⟩
  have hcoe : (((PParabolic.capacitaryPotential p.val e ⟨z.val,hz⟩).toReal : ℝ) : EReal) =
      PParabolic.capacitaryPotential p.val e ⟨z.val,hz⟩ := by
    apply EReal.coe_toReal
    · exact ne_top_of_le_ne_top (EReal.coe_ne_top e.height) hbound.2
    · exact ne_of_gt ((EReal.bot_lt_coe 0).trans_le hbound.1)
  change F.potential T z.val = (PParabolic.capacitaryPotential p.val e ⟨z.val,hz⟩).toReal at heq
  rw [hcompat,heq,hcoe]
  exact he

/-- A whole-space family with the same initial time exists for the original
compact data and dominates its finite-cylinder potential. -/
private theorem compact_potential_le_some_whole_space {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (d : PParabolic.CapacityDatum n) :
    ∃ F : PParabolic.Capacity.Necessity.WholeSpaceCompactHorizonFamily hn p d.compactSet d.height d.isCompact d.height_pos,
      F.sourceStart = d.bottom ∧ ∀ H (z : PParabolic.Capacity.cylinder d), z.val.2 ≤ H →
        PParabolic.capacitaryPotential p.val d z ≤ (F.potential H z.val : EReal) := by
  have htime : ∃ t₁ : ℝ, d.bottom < t₁ ∧ t₁ ≤ d.top ∧
      ∀ y ∈ d.compactSet, t₁ ≤ y.2 := by
    by_cases hne : d.compactSet.Nonempty
    · obtain ⟨x,hx,hmin⟩ := d.isCompact.exists_isMinOn hne continuous_snd.continuousOn
      exact ⟨x.2,(d.subset hx).2.1,(d.subset hx).2.2.le,fun y hy => hmin hy⟩
    · refine ⟨d.top,d.bottom_lt_top,le_rfl,?_⟩
      intro y hy
      exact (hne ⟨y,hy⟩).elim
  obtain ⟨t₁,ht₁,htop,hK⟩ := htime
  have hKbox : d.compactSet ⊆ PParabolic.euclideanBall d.radius ×ˢ Icc t₁ d.top := by
    intro y hy
    exact ⟨(d.subset hy).1,hK y hy,(d.subset hy).2.2.le⟩
  obtain ⟨F,hF⟩ := PParabolic.Capacity.Internal.Necessity.compact_wholeSpace_horizon_family_source hn p d.radius d.height
    d.bottom t₁ d.top d.radius_pos d.height_pos ht₁ htop d.compactSet d.isCompact hKbox
  refine ⟨F,hF,?_⟩
  intro H z hz
  exact compact_potential_le_whole_space_same_start hn p d F hF.symm H z hz

/-- Nested finite domains and the degenerate whole-space comparison. -/
private theorem potential_domain_order_source {n : ℕ} (hn : 2 ≤ n) :
    (∀ (p : PParabolic.Exponent) (d₁ d₂ : PParabolic.CapacityDatum n),
      d₁.compactSet ⊆ d₂.compactSet → d₁.height ≤ d₂.height →
      d₂.bottom ≤ d₁.bottom → d₁.radius ≤ d₂.radius →
      ∀ (z : PParabolic.Capacity.cylinder d₁) (hz₂ : z.val ∈ PParabolic.Capacity.cylinder d₂),
        PParabolic.capacitaryPotential p d₁ z ≤ PParabolic.capacitaryPotential p d₂ ⟨z.val,hz₂⟩ ∧
        (PParabolic.capacitaryPotential p d₁ z).toReal ≤ (PParabolic.capacitaryPotential p d₂ ⟨z.val,hz₂⟩).toReal) ∧
    ∀ (p : {p : PParabolic.Exponent // 2 < p.val}) (d : PParabolic.CapacityDatum n),
      ∃ F : PParabolic.Capacity.Necessity.WholeSpaceCompactHorizonFamily hn p d.compactSet d.height d.isCompact d.height_pos,
        F.sourceStart = d.bottom ∧ ∀ H (z : PParabolic.Capacity.cylinder d), z.val.2 ≤ H →
          PParabolic.capacitaryPotential p.val d z ≤ (F.potential H z.val : EReal) := by
  constructor
  · intro p d₁ d₂ hK ha hb hR z hz₂
    exact ⟨compact_potential_domain_order p d₁ d₂ hK ha hb hR z hz₂,
      PParabolic.Boundary.Internal.Necessity.compact_potential_domain_order_toReal p d₁ d₂ hK ha hb hR z hz₂⟩
  · intro p d
    exact compact_potential_le_some_whole_space hn p d

/-- The singleton source in the cumulative estimate is the potential test set. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.potential_test_set_eq_single_source {n : ℕ} (p : PParabolic.Exponent)
    (Θ : Set (PParabolic.Space n × ℝ)) (j : ℕ) :
    PParabolic.potentialTestSet p Θ j = Θᶜ ∩
      (closure (PParabolic.euclideanBall (PParabolic.potentialScale p j)) ×ˢ
        Icc (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j)) := by
  have hs : 0 < PParabolic.intrinsicTime j := by unfold PParabolic.intrinsicTime; positivity
  unfold PParabolic.potentialTestSet
  rw [closure_prod_eq, closure_Ioo (by linarith : -2*PParabolic.intrinsicTime j - 2*PParabolic.intrinsicTime j ≠ -2*PParabolic.intrinsicTime j)]
  have he : -2*PParabolic.intrinsicTime j - 2*PParabolic.intrinsicTime j = -4*PParabolic.intrinsicTime j := by ring
  rw [he]

private theorem family_upper_transport {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    {K₁ K₂ : Set (PParabolic.Space n × ℝ)} {a₁ a₂ : ℝ}
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hK : K₁ = K₂) (ha : a₁ = a₂)
    (F : PParabolic.Capacity.Necessity.WholeSpaceCompactHorizonFamily hn p K₂ a₂ hK₂ ha₂) (B : ℝ)
    (h : ∀ G : PParabolic.Capacity.Necessity.WholeSpaceCompactHorizonFamily hn p K₁ a₁ hK₁ ha₁,
      G.potential 0 (0,0) ≤ B) : F.potential 0 (0,0) ≤ B := by
  subst K₂
  subst a₂
  exact h F

/-- Degenerate upper comparison for the fixed reception witness. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.potential_upper_degenerate {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (w : PParabolic.Boundary.Internal.Necessity.RemainderWaitingWitness hn p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : PParabolic.IntrinsicData n p.val),
      T.scale = w.L → T.threshold = w.Cstar →
      ∀ (a : ℝ) (ha : 0 < a) (j : ℕ), 1 ≤ j →
        ∃ F : PParabolic.Capacity.Necessity.WholeSpaceCompactHorizonFamily hn p (PParabolic.potentialTestSet p.val T.theta j)
          a (PParabolic.Boundary.Internal.Necessity.potentialTestSet_compact p.val T.theta T.isOpen j) ha,
          PParabolic.capacitaryPotential p.val (PParabolic.Boundary.Internal.Necessity.potentialTestData p.val T.theta T.isOpen a ha j)
            ⟨0,PParabolic.Boundary.Internal.Necessity.potential_origin_mem p.val T.theta T.isOpen a ha j⟩ ≤
              (F.potential 0 (0,0) : EReal) ∧
          F.potential 0 (0,0) ≤ C * PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property)
            T (w.A*a) (mul_pos (lt_trans zero_lt_one w.body.2.2.2.2.2.1) ha) j := by
  classical
  obtain ⟨C,hC,_hshape,hmain⟩ := PParabolic.Boundary.Internal.Necessity.upper_main_cumulative_source_of_witness hn p w
  refine ⟨C,hC,?_⟩
  intro T hTL hTC a ha j hj
  let A := w.A
  have hA : 0 < A := lt_trans zero_lt_one w.body.2.2.2.2.2.1
  have hAa : 0 < A*a := mul_pos hA ha
  let d := PParabolic.Boundary.Internal.Necessity.potentialTestData p.val T.theta T.isOpen a ha j
  have hK : (⋃ k ∈ Finset.Icc j j, T.thetaᶜ ∩
      (closure (PParabolic.euclideanBall (PParabolic.potentialScale p.val j)) ×ˢ
        Icc (-4*PParabolic.intrinsicTime k) (-2*PParabolic.intrinsicTime k))) = d.compactSet := by
    simp only [Finset.Icc_self, Finset.mem_singleton, iUnion_iUnion_eq_left]
    exact (PParabolic.Boundary.Internal.Necessity.potential_test_set_eq_single_source p.val T.theta j).symm
  have hheight : A*a / w.A = a := by
    dsimp [A] at hA ⊢
    field_simp
  have hu := hmain T hTL hTC (A*a) (PParabolic.potentialScale p.val j) hAa
    (PParabolic.Boundary.Necessity.potentialScale_pos p.val j) j j hj le_rfl
  dsimp only at hu
  obtain ⟨hc,_hF,hupper⟩ := hu
  obtain ⟨F,_hstart,hcomp⟩ := Wiener.Necessity.compact_potential_le_some_whole_space hn p d
  have hb := Wiener.Necessity.family_upper_transport hn p hc d.isCompact
    (div_pos hAa (lt_trans zero_lt_one w.body.2.2.2.2.2.1)) d.height_pos
    hK hheight F (min a (C * ∑ k ∈ Finset.Icc j j,
      PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T (A*a) hAa k)) (by
        intro G
        simpa only [hheight] using hupper G)
  refine ⟨F,hcomp 0 ⟨0,PParabolic.Boundary.Internal.Necessity.potential_origin_mem p.val T.theta T.isOpen a ha j⟩ le_rfl,?_⟩
  simpa only [Finset.Icc_self, Finset.sum_singleton,A] using (le_min_iff.mp hb).2

end Wiener.Necessity
end
