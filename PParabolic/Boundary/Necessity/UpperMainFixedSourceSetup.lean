/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.CumulativeUpperDiscussion
public import PParabolic.Boundary.Necessity.StagedRemainderWaitingStatement
public import PParabolic.Capacity.Infrastructure.Necessity.StepOneFixedTail
public import PParabolic.Boundary.Necessity.RemainderGrowthCapacityDisplay
public import PParabolic.Boundary.Necessity.RemainderWaitingFinal
public import PParabolic.Capacity.WholeSpace.WholeSpaceFamilyExistence
public import PParabolic.Analysis.Series.Geometric
public import PParabolic.Boundary.Necessity.RestorationCoreObstacle
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set Filter Wiener Wiener.Capacity Wiener.Sufficiency
open scoped ENNReal Topology

/-- The source height estimate and its saturated-increment consequence. -/
private theorem upper_main_saturated_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp2 : 2 < p.val) :
    let recp := PParabolic.exists_capacitaryReception n hn p (Or.inr hp2)
    let L := Classical.choose recp
    let Cstar := Classical.choose (Classical.choose_spec recp)
    ∀ (T : PParabolic.IntrinsicData n p), T.scale = L → T.threshold = Cstar →
    ∀ (a R0 : ℝ) (ha : 0 < a), 0 < R0 →
    ∀ (N m : ℕ), N ≤ m → ∀ (A : ℝ), ∀ hA : 1 < A,
    let h : ℝ := a / A
    let hh : 0 < h := div_pos ha (by linarith)
    let E : ℕ → Set (PParabolic.Space n × ℝ) := fun j => T.thetaᶜ ∩
      ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
        Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime (j : ℤ)) (-2 * PParabolic.Capacity.Necessity.dyadicTime (j : ℤ)))
    let K : Set (PParabolic.Space n × ℝ) := ⋃ j ∈ Finset.Icc N m, E j
    ∃ hK : IsCompact K,
      ∀ F : PParabolic.Capacity.Necessity.WholeSpaceCompactHorizonFamily hn ⟨p,hp2⟩ K h hK hh,
        (∀ z, 0 ≤ F.potential 0 z ∧ F.potential 0 z ≤ h) ∧
        ((∃ j ∈ Finset.Icc N m, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp2) T a ha j = a) →
          F.potential 0 (0,0) ≤ min h (∑ j ∈ Finset.Icc N m,
            PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp2) T a ha j)) := by
  classical
  dsimp only
  intro T _hscale _hthreshold a R0 ha _hR0 N m _hNm A hA
  let E : ℕ → Set (PParabolic.Space n × ℝ) := fun j => T.thetaᶜ ∩
    ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
      Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime (j : ℤ)) (-2 * PParabolic.Capacity.Necessity.dyadicTime (j : ℤ)))
  let K : Set (PParabolic.Space n × ℝ) := ⋃ j ∈ Finset.Icc N m, E j
  obtain ⟨Ej,K',hEj,hK',_hEjcompact,hKcompact,_hfamily⟩ :=
    (PParabolic.Boundary.Internal.Necessity.necessity_cumulative_discussion_source hn p (Or.inr hp2)).1 T.theta T.isOpen R0 N m
  have hK : IsCompact K := by
    rw [hK',hEj] at hKcompact
    exact hKcompact
  refine ⟨hK, ?_⟩
  intro F
  refine ⟨F.potential_bounds 0, ?_⟩
  intro hsat
  have hω (j : ℕ) : 0 ≤ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp2) T a ha j := by
    let S := PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p (Or.inr hp2) T a ha j
    have hB : BddAbove (S ∪ {0}) := by
      refine ⟨a, ?_⟩
      rintro x (hx | hx)
      · rcases hx with ⟨_hj,_hq,hqa,_hbad⟩
        exact hqa
      · simpa only [Set.mem_singleton_iff.mp hx] using ha.le
    change 0 ≤ sSup (S ∪ {0})
    exact le_csSup hB (Or.inr (Set.mem_singleton 0))
  obtain ⟨j,hj,hja⟩ := hsat
  have hsum : a ≤ ∑ i ∈ Finset.Icc N m, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp2) T a ha i := by
    calc
      a = PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp2) T a ha j := hja.symm
      _ ≤ ∑ i ∈ Finset.Icc N m, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp2) T a ha i :=
        Finset.single_le_sum (fun i _ => hω i) hj
  have hApos : 0 < A := by linarith
  have hh_le : a / A ≤ a := by
    apply (div_le_iff₀ hApos).2
    nlinarith [ha.le]
  exact le_min ((F.potential_bounds 0 (0,0)).2)
    (((F.potential_bounds 0 (0,0)).2).trans (hh_le.trans hsum))

private theorem finite_increment_excess (I : Finset ℕ) (w : ℕ → ℝ) (a η : ℝ)
    (hη : 0 < η) (hw : ∀ j ∈ I, w j < a) :
    ∃ b : ℕ → ℝ, (∀ j ∈ I, w j < b j ∧ b j < a) ∧
      ∑ j ∈ I, b j ≤ (∑ j ∈ I, w j) + η := by
  let d := η / ((I.card : ℝ) + 1)
  have hd : 0 < d := by dsimp [d]; positivity
  let b : ℕ → ℝ := fun j => w j + min ((a - w j)/2) d
  refine ⟨b, ?_, ?_⟩
  · intro j hj
    have hgap : 0 < (a - w j)/2 := by linarith [hw j hj]
    have hmin : 0 < min ((a - w j)/2) d := lt_min hgap hd
    have hle := min_le_left ((a - w j)/2) d
    dsimp [b]
    constructor <;> linarith
  · have hterm : ∀ j ∈ I, b j ≤ w j + d := by
      intro j _
      dsimp [b]
      linarith [min_le_right ((a-w j)/2) d]
    calc
      ∑ j ∈ I, b j ≤ ∑ j ∈ I, (w j + d) := Finset.sum_le_sum hterm
      _ = (∑ j ∈ I, w j) + (I.card : ℝ)*d := by simp [Finset.sum_add_distrib]
      _ ≤ (∑ j ∈ I, w j) + η := by
        have hden : 0 < (I.card : ℝ) + 1 := by positivity
        have hfrac : (I.card : ℝ)*d ≤ η := by
          dsimp [d]
          have hcard : (0 : ℝ) ≤ I.card := by positivity
          rw [← mul_div_assoc, div_le_iff₀ hden]
          nlinarith
        linarith


private theorem intrinsic_omega_bounds_for_tail_aux {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (T : PParabolic.IntrinsicData n p) (a : ℝ) (ha : 0 < a)
    (j : ℕ) :
    0 ≤ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j ∧
      PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j ≤ a := by
  classical
  let A := PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p hp T a ha j
  have hB : BddAbove (A ∪ {0}) := by
    refine ⟨a, ?_⟩
    rintro x (hx | hx)
    · rcases hx with ⟨_hj, _hq, hqa, _hbad⟩
      exact hqa
    · simpa only [Set.mem_singleton_iff.mp hx] using ha.le
  constructor
  · change 0 ≤ sSup (A ∪ {0})
    exact le_csSup hB (Or.inr (Set.mem_singleton 0))
  · change sSup (A ∪ {0}) ≤ a
    apply csSup_le (s := A ∪ {0}) (by exact ⟨0, Or.inr (Set.mem_singleton 0)⟩)
    rintro x (hx | hx)
    · rcases hx with ⟨_hj, _hq, hqa, _hbad⟩
      exact hqa
    · simpa only [Set.mem_singleton_iff.mp hx] using ha.le



/-- At the non-saturated source tail, choose strictly larger positive increments
with the prescribed arbitrarily small finite total excess. -/
private theorem upper_main_finite_increment_choice {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp2 : 2 < p.val) :
    let recp := PParabolic.exists_capacitaryReception n hn p (Or.inr hp2)
    let L := Classical.choose recp
    let Cstar := Classical.choose (Classical.choose_spec recp)
    ∀ (T : PParabolic.IntrinsicData n p), T.scale = L → T.threshold = Cstar →
    ∀ (a : ℝ) (ha : 0 < a) (N m : ℕ),
    (∀ j ∈ Finset.Icc N m, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp2) T a ha j < a) →
    ∀ η : ℝ, 0 < η →
    ∃ b : ℕ → ℝ,
      (∀ j ∈ Finset.Icc N m, 0 < b j ∧
        PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp2) T a ha j < b j ∧ b j < a) ∧
      ∑ j ∈ Finset.Icc N m, b j ≤
        (∑ j ∈ Finset.Icc N m, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp2) T a ha j) + η := by
  dsimp only
  intro T _hscale _hthreshold a ha N m hnon η hη
  obtain ⟨b,hbounds,hsum⟩ := finite_increment_excess (Finset.Icc N m)
    (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp2) T a ha) a η hη hnon
  refine ⟨b, ?_, hsum⟩
  intro j hj
  have h := hbounds j hj
  have hnonneg := (intrinsic_omega_bounds_for_tail_aux hn p (Or.inr hp2) T a ha j).1
  exact ⟨lt_of_le_of_lt hnonneg h.1,h.1,h.2⟩

/-- The height bound, saturated alternative, and finite-excess choice together. -/
private theorem upper_main_height_and_finite_choice {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp2 : 2 < p.val) :
    let recp := PParabolic.exists_capacitaryReception n hn p (Or.inr hp2)
    let L := Classical.choose recp
    let Cstar := Classical.choose (Classical.choose_spec recp)
    ∀ (T : PParabolic.IntrinsicData n p), T.scale = L → T.threshold = Cstar →
    ∀ (a R0 : ℝ) (ha : 0 < a), 0 < R0 →
    ∀ (N m : ℕ), N ≤ m → ∀ (A : ℝ), ∀ hA : 1 < A,
    let h : ℝ := a / A
    let hh : 0 < h := div_pos ha (by linarith)
    let E : ℕ → Set (PParabolic.Space n × ℝ) := fun j => T.thetaᶜ ∩
      ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
        Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime (j : ℤ)) (-2 * PParabolic.Capacity.Necessity.dyadicTime (j : ℤ)))
    let K : Set (PParabolic.Space n × ℝ) := ⋃ j ∈ Finset.Icc N m, E j
    ∃ hK : IsCompact K,
      ∀ F : PParabolic.Capacity.Necessity.WholeSpaceCompactHorizonFamily hn ⟨p,hp2⟩ K h hK hh,
        (∀ z, 0 ≤ F.potential 0 z ∧ F.potential 0 z ≤ h) ∧
        ((∃ j ∈ Finset.Icc N m, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp2) T a ha j = a) →
          F.potential 0 (0,0) ≤ min h (∑ j ∈ Finset.Icc N m,
            PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp2) T a ha j)) ∧
        ((∀ j ∈ Finset.Icc N m, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp2) T a ha j < a) →
          ∀ η : ℝ, 0 < η → ∃ b : ℕ → ℝ,
          (∀ j ∈ Finset.Icc N m, 0 < b j ∧
            PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp2) T a ha j < b j ∧ b j < a) ∧
          ∑ j ∈ Finset.Icc N m, b j ≤
            (∑ j ∈ Finset.Icc N m, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp2) T a ha j) + η) := by
  dsimp only
  intro T hscale hthreshold a R0 ha hR0 N m hNm A hA
  obtain ⟨hK, hsat⟩ := upper_main_saturated_source hn p hp2 T hscale hthreshold
    a R0 ha hR0 N m hNm A hA
  refine ⟨hK, ?_⟩
  intro F
  refine ⟨(hsat F).1, (hsat F).2, ?_⟩
  intro hnon η hη
  exact upper_main_finite_increment_choice hn p hp2 T hscale hthreshold a ha N m hnon η hη

/-- The finite-excess choice together with the actual source core neighborhoods. -/
private theorem upper_main_finite_choice_and_core_neighborhoods {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp2 : 2 < p.val) :
    let recp := PParabolic.exists_capacitaryReception n hn p (Or.inr hp2)
    let L := Classical.choose recp
    let Cstar := Classical.choose (Classical.choose_spec recp)
    ∀ (T : PParabolic.IntrinsicData n p), T.scale = L → T.threshold = Cstar →
    ∀ (a R0 : ℝ) (ha : 0 < a) (N m : ℕ), 1 ≤ N →
    (∀ j ∈ Finset.Icc N m, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp2) T a ha j < a) →
    ∀ η : ℝ, 0 < η →
    ∃ b : ℕ → ℝ,
      (∀ j ∈ Finset.Icc N m, 0 < b j ∧
        PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp2) T a ha j < b j ∧ b j < a) ∧
      (∑ j ∈ Finset.Icc N m, b j ≤
        (∑ j ∈ Finset.Icc N m, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp2) T a ha j) + η) ∧
      ∀ j ∈ Finset.Icc N m, ∀ hb : 0 < b j,
        let ρ := PParabolic.intrinsicRadius p j (b j) hb
        let s := PParabolic.Capacity.Necessity.dyadicTime (j : ℤ)
        let d := PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j (b j) hb
        let E := T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ Icc (-4*s) (-2*s))
        ∃ (O : Set (PParabolic.Space n × ℝ)) (hO : IsCompact O)
          (hOQ : O ⊆ PParabolic.Capacity.cylinder d),
          PParabolic.Capacity.Internal.Necessity.innerCore E ρ ⊆ interior O ∧
          (PParabolic.Capacity.Internal.Necessity.innerCore E ρ = ∅ → O = ∅) ∧
          O ⊆ PParabolic.euclideanBall (2*ρ) ×ˢ Ioo (-9*s/2) (-3*s/2) ∧
          let dO : PParabolic.CapacityDatum n :=
            { d with compactSet := O, isCompact := hO, subset := hOQ }
          (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p (Or.inr hp2) dO)
            (Subtype.val ⁻¹' O) < ⊤ ∧
          ((PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p (Or.inr hp2) dO)
            (Subtype.val ⁻¹' O)).toReal ≤ 2*Cstar*b j*ρ^n := by
  dsimp only
  intro T hTL hTC a R0 ha N m hN hnon η hη
  obtain ⟨b,hb,hsum⟩ := upper_main_finite_increment_choice hn p hp2 T hTL hTC a ha N m hnon η hη
  refine ⟨b,hb,hsum,?_⟩
  intro j hj hpos
  have hj1 : 1 ≤ j := hN.trans (Finset.mem_Icc.mp hj).1
  obtain ⟨O,hO,hOQ,_hK,hcore,hempty,hband,hfinite,hcap⟩ :=
    PParabolic.Capacity.Internal.Necessity.intrinsic_inner_neighborhood_capacity_source hn p (Or.inr hp2) T a ha j hj1
      (b j) hpos (hb j hj).2.2.le (hb j hj).2.1 R0
  refine ⟨O,hO,hOQ,hcore,hempty,hband,hfinite,?_⟩
  simpa only [hTC] using hcap

/-- A single family of outer neighborhoods, fixed before finite truncations. -/
private theorem upper_main_outer_neighborhood_family {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) :
    ∃ (L Cstar c₀ η : ℝ) (hL : 4 < L),
      (0 < Cstar ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < η ∧ η < 1/4 ∧
      (p.val.val < 2 → L = 8) ∧
      ∀ (q R : ℝ) (hq : 0 < q) (hR : 0 < R),
        let s := q ^ (2-p.val.val) * R ^ p.val.val
        ∀ (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K),
          K ⊆ closure (PParabolic.euclideanBall R ×ˢ Ioo (-4*s) (-2*s)) →
        ∀ (a : ℝ) (ha : 0 < a),
        ∃ hKQ : K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (8*L*R)) (-5*s) s,
        let cd : PParabolic.CapacityDatum n :=
          { radius := 8*L*R, bottom := -5*s, top := s, height := a, compactSet := K,
            radius_pos := by
              have _hLpos : 0 < L := by linarith
              positivity
            bottom_lt_top := by
              have hspos : 0 < s := by dsimp [s]; positivity
              linarith
            height_pos := ha, isCompact := hK, subset := hKQ }
        Cstar * (q*R^n) < (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p.val (Or.inr p.property) cd).toReal →
        (2 < p.val.val → ∀ x ∈ PParabolic.euclideanBall (L*R), ∀ t ∈ Icc (-s) (s/2),
          ∃ hz : (x,t) ∈ PParabolic.Capacity.cylinder cd,
            (q : EReal) ≤ PParabolic.capacitaryPotential p.val cd ⟨(x,t),hz⟩) ∧
        (p.val.val < 2 → ∀ x ∈ PParabolic.euclideanBall R, ∀ t ∈ Icc (-η*s) (η*s),
          ∃ hz : (x,t) ∈ PParabolic.Capacity.cylinder cd,
            (c₀*q : EReal) ≤ PParabolic.capacitaryPotential p.val cd ⟨(x,t),hz⟩)) ∧
    ∃ B₀ : ℝ, 0 < B₀ ∧ ∃ C : ℝ, C = (2:ℝ)^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val + 1) ∧ 0 < C ∧
      ∀ (T : PParabolic.IntrinsicData n p.val), T.scale = L → T.threshold = Cstar →
      ∀ (a R₀ : ℝ) (ha : 0 < a), 0 < R₀ →
      ∀ (q : ℕ → ℝ) (hq : ∀ j, 0 < q j),
      (∀ j, 1 ≤ j → q j < a ∧ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < q j) →
      ∃ (G : ℕ → Set (PParabolic.Space n × ℝ)) (hG : ∀ j, IsCompact (G j)),
      ∀ j, 1 ≤ j →
        let s := PParabolic.intrinsicTime j
        let ρ := PParabolic.intrinsicRadius p.val j (q j) (hq j)
        let E := T.thetaᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*s) (-2*s))
        let F := PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ
        F ⊆ interior (G j) ∧
        G j ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-9*s/2) (-3*s/2) ∧
        (∀ z ∈ G j, ρ/2 ≤ PParabolic.spatialLength z.1) ∧ 0 < ρ/2 ∧
        (∀ R : ℝ, 0 < R →
          PParabolic.wholeSpaceCapacity hn p (G j ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
            ((hG j).inter_right (isClosed_closure.prod isClosed_univ)) ha ≤
            ENNReal.ofReal (C * B₀ * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val))) ∧
        (∀ R : ℝ, 0 < R →
          (PParabolic.wholeSpaceCapacity hn p (G j ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
            ((hG j).inter_right (isClosed_closure.prod isClosed_univ)) ha).toReal ≤
            C * B₀ * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val)) := by
  classical
  obtain ⟨L,Cstar,c₀,η,hL,hrec,B₀,hB,C,hC,hCpos,hdata⟩ :=
    PParabolic.Boundary.Internal.Necessity.remainder_growth_capacity_display hn p
  refine ⟨L,Cstar,c₀,η,hL,hrec,B₀,hB,C,hC,hCpos,?_⟩
  intro T hTL hTC a R₀ ha hR₀ q hq hqbound
  have hx : ∀ j, ∃ (G : Set (PParabolic.Space n × ℝ)) (hG : IsCompact G),
      1 ≤ j →
        let s := PParabolic.intrinsicTime j
        let ρ := PParabolic.intrinsicRadius p.val j (q j) (hq j)
        let E := T.thetaᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*s) (-2*s))
        let F := PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ
        F ⊆ interior G ∧
        G ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-9*s/2) (-3*s/2) ∧
        (∀ z ∈ G, ρ/2 ≤ PParabolic.spatialLength z.1) ∧ 0 < ρ/2 ∧
        (∀ R : ℝ, 0 < R →
          PParabolic.wholeSpaceCapacity hn p (G ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
            (hG.inter_right (isClosed_closure.prod isClosed_univ)) ha ≤
            ENNReal.ofReal (C * B₀ * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val))) ∧
        (∀ R : ℝ, 0 < R →
          (PParabolic.wholeSpaceCapacity hn p (G ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
            (hG.inter_right (isClosed_closure.prod isClosed_univ)) ha).toReal ≤
            C * B₀ * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val)) := by
    intro j
    by_cases hj : 1 ≤ j
    · obtain ⟨G,hG,hprop⟩ := hdata T hTL hTC a R₀ ha hR₀ j hj (q j) (hq j)
        (hqbound j hj).1 (hqbound j hj).2
      exact ⟨G,hG,fun _ => hprop⟩
    · exact ⟨∅,isCompact_empty,fun hj' => (hj hj').elim⟩
  choose G hG hprop using hx
  exact ⟨G,hG,hprop⟩

private theorem upper_main_constructed_height_and_finite_choice {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp2 : 2 < p.val) :
    let recp := PParabolic.exists_capacitaryReception n hn p (Or.inr hp2)
    let L := Classical.choose recp
    let Cstar := Classical.choose (Classical.choose_spec recp)
    ∀ (T : PParabolic.IntrinsicData n p), T.scale = L → T.threshold = Cstar →
    ∀ (a R0 : ℝ) (ha : 0 < a), 0 < R0 →
    ∀ (N m : ℕ), N ≤ m → ∀ (A : ℝ), ∀ hA : 1 < A,
    let h : ℝ := a / A
    let hh : 0 < h := div_pos ha (by linarith)
    let E : ℕ → Set (PParabolic.Space n × ℝ) := fun j => T.thetaᶜ ∩
      ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
        Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime (j : ℤ)) (-2 * PParabolic.Capacity.Necessity.dyadicTime (j : ℤ)))
    let K : Set (PParabolic.Space n × ℝ) := ⋃ j ∈ Finset.Icc N m, E j
    ∃ hK : IsCompact K,
      ∃ F : PParabolic.Capacity.Necessity.WholeSpaceCompactHorizonFamily hn ⟨p,hp2⟩ K h hK hh,
        (∀ z, 0 ≤ F.potential 0 z ∧ F.potential 0 z ≤ h) ∧
        ((∃ j ∈ Finset.Icc N m, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp2) T a ha j = a) →
          F.potential 0 (0,0) ≤ min h (∑ j ∈ Finset.Icc N m,
            PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp2) T a ha j)) ∧
        ((∀ j ∈ Finset.Icc N m, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp2) T a ha j < a) →
          ∀ η : ℝ, 0 < η → ∃ b : ℕ → ℝ,
          (∀ j ∈ Finset.Icc N m, 0 < b j ∧
            PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp2) T a ha j < b j ∧ b j < a) ∧
          ∑ j ∈ Finset.Icc N m, b j ≤
            (∑ j ∈ Finset.Icc N m, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp2) T a ha j) + η) := by
  dsimp only
  intro T hscale hthreshold a R0 ha hR0 N m hNm A hA
  obtain ⟨hK, hF⟩ := upper_main_height_and_finite_choice hn p hp2 T hscale hthreshold
    a R0 ha hR0 N m hNm A hA
  obtain ⟨F⟩ := PParabolic.Capacity.Internal.Necessity.compact_wholeSpace_horizon_family_exists hn ⟨p,hp2⟩ _ (a/A) hK
    (div_pos ha (by linarith))
  exact ⟨hK,F,hF F⟩


private theorem finite_excess_fixed_sequence (w : ℕ → ℝ) (a η : ℝ)
    (hη : 0 < η) (hw : ∀ j, 0 ≤ w j ∧ w j < a) :
    ∃ b : ℕ → ℝ, (∀ j, 0 < b j ∧ w j < b j ∧ b j < a) ∧
      ∀ I : Finset ℕ, (∑ j ∈ I, b j) ≤ (∑ j ∈ I, w j) + η := by
  classical
  let d : ℕ → ℝ := fun j => η * (1/2:ℝ)^(j+1)
  let b : ℕ → ℝ := fun j => w j + min ((a-w j)/2) (d j)
  have hd (j : ℕ) : 0 < d j := by dsimp [d]; positivity
  refine ⟨b,?_,?_⟩
  · intro j
    have hgap : 0 < (a-w j)/2 := by linarith [(hw j).2]
    have hmin : 0 < min ((a-w j)/2) (d j) := lt_min hgap (hd j)
    have hle := min_le_left ((a-w j)/2) (d j)
    dsimp [b]
    constructor
    · linarith [(hw j).1]
    constructor <;> linarith [(hw j).2]
  · intro I
    have hgeom := PParabolic.Analysis.Internal.Selection.geometric_tail (1/2:ℝ) (by norm_num) (by norm_num)
    have hsum : (∑ j ∈ I, (1/2:ℝ)^(j+1)) ≤ 1 := by
      have h := hgeom.1.sum_le_tsum I (fun j _ => pow_nonneg (by norm_num) _)
      rw [hgeom.2] at h
      norm_num at h
      exact h
    have hbd : (∑ j ∈ I, d j) ≤ η := by
      dsimp [d]
      rw [← Finset.mul_sum]
      nlinarith [mul_le_mul_of_nonneg_left hsum hη.le]
    calc
      ∑ j ∈ I, b j ≤ ∑ j ∈ I, (w j + d j) := by
        apply Finset.sum_le_sum
        intro j _
        dsimp [b]
        linarith [min_le_right ((a-w j)/2) (d j)]
      _ = (∑ j ∈ I, w j) + ∑ j ∈ I, d j := by rw [Finset.sum_add_distrib]
      _ ≤ (∑ j ∈ I, w j) + η := by linarith

/-- One intrinsic increment family works for every finite source tail. -/
private theorem upper_main_fixed_increment_sequence {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp2 : 2 < p.val) (T : PParabolic.IntrinsicData n p)
    (a : ℝ) (ha : 0 < a) (η : ℝ) (hη : 0 < η)
    (hnon : ∀ j, 1 ≤ j → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp2) T a ha j < a) :
    ∃ b : ℕ → ℝ,
      (∀ j, 1 ≤ j → 0 < b j ∧ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp2) T a ha j < b j ∧ b j < a) ∧
      ∀ I : Finset ℕ, (∀ j ∈ I, 1 ≤ j) →
        (∑ j ∈ I, b j) ≤ (∑ j ∈ I, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp2) T a ha j) + η := by
  classical
  let w : ℕ → ℝ := fun j => if 1 ≤ j then PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp2) T a ha j else 0
  have hw : ∀ j, 0 ≤ w j ∧ w j < a := by
    intro j
    by_cases hj : 1 ≤ j
    · simp only [w, if_pos hj]
      exact ⟨(intrinsic_omega_bounds_for_tail_aux hn p (Or.inr hp2) T a ha j).1, hnon j hj⟩
    · simp only [w, if_neg hj]
      exact ⟨le_rfl,ha⟩
  obtain ⟨b,hb,hsum⟩ := finite_excess_fixed_sequence w a η hη hw
  refine ⟨b,?_,?_⟩
  · intro j hj
    simpa only [w,if_pos hj] using hb j
  · intro I hI
    have h := hsum I
    have heq : (∑ j ∈ I, w j) = ∑ j ∈ I, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp2) T a ha j := by
      apply Finset.sum_congr rfl
      intro j hj
      simp only [w,if_pos (hI j hj)]
    simpa only [heq] using h


private theorem waiting_height_arithmetic (A : ℝ) (hA : 1 < A) :
    1 < A ∧ ∀ a : ℝ, 0 < a → 0 < a / A ∧ a / A ≤ a := by
  refine ⟨hA, ?_⟩
  intro a ha
  have hp : 0 < A := lt_trans zero_lt_one hA
  exact ⟨div_pos ha hp, div_le_self ha.le (le_of_lt hA)⟩

/-- Assuming the waiting-time statement `hW : RemainderWaitingStatement hn p`,
the waiting height uses its supplied constant. -/
private theorem upper_main_waiting_height {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (hW : PParabolic.Boundary.Internal.Necessity.RemainderWaitingStatement hn p) :
    let h1 := Classical.choose_spec hW
    let h2 := Classical.choose_spec h1
    let h3 := Classical.choose_spec h2
    let h4 := Classical.choose_spec h3
    let h5 := Classical.choose_spec h4
    let h6 := Classical.choose_spec h5.2
    let h7 := Classical.choose_spec h6.2
    let A := Classical.choose h7.2.2.2
    1 < A ∧ ∀ a : ℝ, 0 < a → 0 < a/A ∧ a/A ≤ a := by
  let h1 := Classical.choose_spec hW
  let h2 := Classical.choose_spec h1
  let h3 := Classical.choose_spec h2
  let h4 := Classical.choose_spec h3
  let h5 := Classical.choose_spec h4
  let h6 := Classical.choose_spec h5.2
  let h7 := Classical.choose_spec h6.2
  let A := Classical.choose h7.2.2.2
  have hA : 1 < A := (Classical.choose_spec h7.2.2.2).1
  exact waiting_height_arithmetic A hA

private theorem fixed_neighborhood_obstacle_families {n : ℕ}
    (C F O G : ℕ → Set (PParabolic.Space n × ℝ)) (s : ℕ → ℝ) (h : ℝ)
    (hh : 0 ≤ h) (hs : ∀ j, 0 < s j)
    (hC : ∀ j, IsCompact (C j)) (hF : ∀ j, IsCompact (F j))
    (hCO : ∀ j, C j ⊆ interior (O j)) (hFG : ∀ j, F j ⊆ interior (G j))
    (hOband : ∀ j, O j ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Icc (-9*s j/2) (-3*s j/2))
    (hGband : ∀ j, G j ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Icc (-9*s j/2) (-3*s j/2)) :
    ∃ θ ψ : ℕ → PParabolic.Space n × ℝ → ℝ, ∀ j,
      (ContDiff ℝ (⊤ : ℕ∞) (θ j) ∧ HasCompactSupport (θ j) ∧
       tsupport (θ j) ⊆ O j ∧ (∀ z, 0 ≤ θ j z ∧ θ j z ≤ h) ∧
       (∀ᶠ z in 𝓝ˢ (C j), θ j z = h) ∧ (∀ z ∈ tsupport (θ j), z.2 < -s j)) ∧
      (ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ HasCompactSupport (ψ j) ∧
       tsupport (ψ j) ⊆ G j ∧ (∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ h) ∧
       (∀ᶠ z in 𝓝ˢ (F j), ψ j z = h) ∧ (∀ z ∈ tsupport (ψ j), z.2 < -s j)) := by
  classical
  have hc := fun j => PParabolic.Boundary.Internal.Necessity.restoration_core_obstacle (C j) (O j) (hC j) (hCO j)
    (s j) h (hs j) hh (hOband j)
  have hf := fun j => PParabolic.Boundary.Internal.Necessity.restoration_core_obstacle (F j) (G j) (hF j) (hFG j)
    (s j) h (hs j) hh (hGband j)
  choose θ hθ using hc
  choose ψ hψ using hf
  exact ⟨θ,ψ,fun j => ⟨hθ j,hψ j⟩⟩

/-- A single increment sequence handles every nonsaturated finite truncation,
without assuming nonsaturation outside the truncation. -/
private theorem fixed_increments_allow_saturation (w : ℕ → ℝ) (a η : ℝ)
    (ha : 0 < a) (hη : 0 < η) (hw : ∀ j, 0 ≤ w j ∧ w j ≤ a) :
    ∃ b : ℕ → ℝ,
      (∀ j, 0 < b j ∧ w j ≤ b j ∧ b j ≤ a ∧ (w j < a → w j < b j ∧ b j < a)) ∧
      ∀ I : Finset ℕ, (∑ j ∈ I, b j) ≤ (∑ j ∈ I, w j) + η := by
  classical
  let d : ℕ → ℝ := fun j => η * (1/2:ℝ)^(j+1)
  let b : ℕ → ℝ := fun j => w j + min ((a-w j)/2) (d j)
  have hd (j : ℕ) : 0 < d j := by dsimp [d]; positivity
  have hgap (j : ℕ) : 0 ≤ (a-w j)/2 := by linarith [(hw j).2]
  refine ⟨b,?_,?_⟩
  · intro j
    have hmin : 0 ≤ min ((a-w j)/2) (d j) := le_min (hgap j) (hd j).le
    have hle := min_le_left ((a-w j)/2) (d j)
    have hpos : 0 < b j := by
      dsimp [b]
      by_cases hw0 : 0 < w j
      · linarith
      · have hwz : w j = 0 := le_antisymm (le_of_not_gt hw0) (hw j).1
        have hg : 0 < (a-w j)/2 := by rw [hwz]; linarith
        have hm : 0 < min ((a-w j)/2) (d j) := lt_min hg (hd j)
        linarith
    refine ⟨hpos, ?_, ?_, ?_⟩
    · dsimp [b]; linarith
    · dsimp [b]; linarith [(hw j).2]
    · intro hwa
      have hg : 0 < (a-w j)/2 := by linarith
      have hm : 0 < min ((a-w j)/2) (d j) := lt_min hg (hd j)
      dsimp [b]
      constructor <;> linarith
  · intro I
    have hgeom := PParabolic.Analysis.Internal.Selection.geometric_tail (1/2:ℝ) (by norm_num) (by norm_num)
    have hsum : (∑ j ∈ I, (1/2:ℝ)^(j+1)) ≤ 1 := by
      have h := hgeom.1.sum_le_tsum I (fun j _ => pow_nonneg (by norm_num) _)
      rw [hgeom.2] at h
      norm_num at h
      exact h
    have hbd : (∑ j ∈ I, d j) ≤ η := by
      dsimp [d]
      rw [← Finset.mul_sum]
      nlinarith [mul_le_mul_of_nonneg_left hsum hη.le]
    calc
      ∑ j ∈ I, b j ≤ ∑ j ∈ I, (w j + d j) := by
        apply Finset.sum_le_sum
        intro j _
        dsimp [b]
        linarith [min_le_right ((a-w j)/2) (d j)]
      _ = (∑ j ∈ I, w j) + ∑ j ∈ I, d j := by rw [Finset.sum_add_distrib]
      _ ≤ (∑ j ∈ I, w j) + η := by linarith

/-- Intrinsic increments fixed for all indices, with the strict inequality
required only at indices that are actually nonsaturated. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.upper_main_fixed_increments_allow_saturation {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp2 : 2 < p.val) (T : PParabolic.IntrinsicData n p)
    (a : ℝ) (ha : 0 < a) (η : ℝ) (hη : 0 < η) :
    ∃ b : ℕ → ℝ,
      (∀ j, 0 < b j ∧ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp2) T a ha j ≤ b j ∧ b j ≤ a ∧
        (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp2) T a ha j < a →
          PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp2) T a ha j < b j ∧ b j < a)) ∧
      ∀ I : Finset ℕ, (∑ j ∈ I, b j) ≤
        (∑ j ∈ I, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp2) T a ha j) + η := by
  apply Wiener.Necessity.fixed_increments_allow_saturation _ a η ha hη
  intro j
  exact Wiener.Necessity.intrinsic_omega_bounds_for_tail_aux hn p (Or.inr hp2) T a ha j

/-- Choose the actual source core neighborhoods once for all indices; at
nonsaturated indices they retain the source support and capacity bounds. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.source_core_neighborhood_family_allow_saturation {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp2 : 2 < p.val) (T : PParabolic.IntrinsicData n p)
    (a R₀ : ℝ) (ha : 0 < a) (q : ℕ → ℝ) (hq : ∀ j, 0 < q j)
    (hqa : ∀ j, q j ≤ a) :
    ∃ (O : ℕ → Set (PParabolic.Space n × ℝ)) (hO : ∀ j, IsCompact (O j)),
    ∀ j, 1 ≤ j → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp2) T a ha j < q j →
      let ρ := PParabolic.intrinsicRadius p j (q j) (hq j)
      let s := PParabolic.Capacity.Necessity.dyadicTime (j : ℤ)
      let d := PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j (q j) (hq j)
      let E := T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R₀} ×ˢ Icc (-4*s) (-2*s))
      ∃ hOQ : O j ⊆ PParabolic.Capacity.cylinder d,
        PParabolic.Capacity.Internal.Necessity.innerCore E ρ ⊆ interior (O j) ∧
        (PParabolic.Capacity.Internal.Necessity.innerCore E ρ = ∅ → O j = ∅) ∧
        O j ⊆ PParabolic.euclideanBall (2*ρ) ×ˢ Ioo (-9*s/2) (-3*s/2) ∧
        let dO : PParabolic.CapacityDatum n :=
          { d with compactSet := O j, isCompact := hO j, subset := hOQ }
        (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p (Or.inr hp2) dO)
          (Subtype.val ⁻¹' O j) < ⊤ ∧
        ((PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p (Or.inr hp2) dO)
          (Subtype.val ⁻¹' O j)).toReal ≤ 2*T.threshold*(q j)*ρ^n := by
  classical
  have hdata : ∀ j, ∃ (O : Set (PParabolic.Space n × ℝ)) (hO : IsCompact O),
      1 ≤ j → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp2) T a ha j < q j →
      let ρ := PParabolic.intrinsicRadius p j (q j) (hq j)
      let s := PParabolic.Capacity.Necessity.dyadicTime (j : ℤ)
      let d := PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j (q j) (hq j)
      let E := T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R₀} ×ˢ Icc (-4*s) (-2*s))
      ∃ hOQ : O ⊆ PParabolic.Capacity.cylinder d,
        PParabolic.Capacity.Internal.Necessity.innerCore E ρ ⊆ interior O ∧
        (PParabolic.Capacity.Internal.Necessity.innerCore E ρ = ∅ → O = ∅) ∧
        O ⊆ PParabolic.euclideanBall (2*ρ) ×ˢ Ioo (-9*s/2) (-3*s/2) ∧
        let dO : PParabolic.CapacityDatum n :=
          { d with compactSet := O, isCompact := hO, subset := hOQ }
        (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p (Or.inr hp2) dO)
          (Subtype.val ⁻¹' O) < ⊤ ∧
        ((PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p (Or.inr hp2) dO)
          (Subtype.val ⁻¹' O)).toReal ≤ 2*T.threshold*(q j)*ρ^n := by
    intro j
    by_cases hcond : 1 ≤ j ∧ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp2) T a ha j < q j
    · obtain ⟨O,hO,hOQ,_hK,hcore,hempty,hband,hfinite,hcap⟩ :=
        PParabolic.Capacity.Internal.Necessity.intrinsic_inner_neighborhood_capacity_source hn p (Or.inr hp2) T a ha j hcond.1
          (q j) (hq j) (hqa j) hcond.2 R₀
      exact ⟨O,hO,fun _ _ => ⟨hOQ,hcore,hempty,hband,hfinite,hcap⟩⟩
    · exact ⟨∅,isCompact_empty,fun hj hω => (hcond ⟨hj,hω⟩).elim⟩
  choose O hO hprop using hdata
  exact ⟨O,hO,hprop⟩

private theorem upper_main_outer_neighborhood_family_allow_saturation {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) :
    ∃ (L Cstar c₀ η : ℝ) (hL : 4 < L),
      (0 < Cstar ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < η ∧ η < 1/4 ∧
      (p.val.val < 2 → L = 8) ∧
      ∀ (q R : ℝ) (hq : 0 < q) (hR : 0 < R),
        let s := q ^ (2-p.val.val) * R ^ p.val.val
        ∀ (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K),
          K ⊆ closure (PParabolic.euclideanBall R ×ˢ Ioo (-4*s) (-2*s)) →
        ∀ (a : ℝ) (ha : 0 < a),
        ∃ hKQ : K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (8*L*R)) (-5*s) s,
        let cd : PParabolic.CapacityDatum n :=
          { radius := 8*L*R, bottom := -5*s, top := s, height := a, compactSet := K,
            radius_pos := by
              have _hLpos : 0 < L := by linarith
              positivity
            bottom_lt_top := by
              have hspos : 0 < s := by dsimp [s]; positivity
              linarith
            height_pos := ha, isCompact := hK, subset := hKQ }
        Cstar * (q*R^n) < (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p.val (Or.inr p.property) cd).toReal →
        (2 < p.val.val → ∀ x ∈ PParabolic.euclideanBall (L*R), ∀ t ∈ Icc (-s) (s/2),
          ∃ hz : (x,t) ∈ PParabolic.Capacity.cylinder cd,
            (q : EReal) ≤ PParabolic.capacitaryPotential p.val cd ⟨(x,t),hz⟩) ∧
        (p.val.val < 2 → ∀ x ∈ PParabolic.euclideanBall R, ∀ t ∈ Icc (-η*s) (η*s),
          ∃ hz : (x,t) ∈ PParabolic.Capacity.cylinder cd,
            (c₀*q : EReal) ≤ PParabolic.capacitaryPotential p.val cd ⟨(x,t),hz⟩)) ∧
    ∃ B₀ : ℝ, 0 < B₀ ∧ ∃ C : ℝ, C = (2:ℝ)^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val + 1) ∧ 0 < C ∧
      ∀ (T : PParabolic.IntrinsicData n p.val), T.scale = L → T.threshold = Cstar →
      ∀ (a R₀ : ℝ) (ha : 0 < a), 0 < R₀ →
      ∀ (q : ℕ → ℝ) (hq : ∀ j, 0 < q j),
      (∀ j, 1 ≤ j → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < q j → q j < a) →
      ∃ (G : ℕ → Set (PParabolic.Space n × ℝ)) (hG : ∀ j, IsCompact (G j)),
      ∀ j, 1 ≤ j → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < q j →
        let s := PParabolic.intrinsicTime j
        let ρ := PParabolic.intrinsicRadius p.val j (q j) (hq j)
        let E := T.thetaᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*s) (-2*s))
        let F := PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ
        F ⊆ interior (G j) ∧
        G j ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-9*s/2) (-3*s/2) ∧
        (∀ z ∈ G j, ρ/2 ≤ PParabolic.spatialLength z.1) ∧ 0 < ρ/2 ∧
        (∀ R : ℝ, 0 < R →
          PParabolic.wholeSpaceCapacity hn p (G j ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
            ((hG j).inter_right (isClosed_closure.prod isClosed_univ)) ha ≤
            ENNReal.ofReal (C * B₀ * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val))) ∧
        (∀ R : ℝ, 0 < R →
          (PParabolic.wholeSpaceCapacity hn p (G j ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
            ((hG j).inter_right (isClosed_closure.prod isClosed_univ)) ha).toReal ≤
            C * B₀ * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val)) := by
  classical
  obtain ⟨L,Cstar,c₀,η,hL,hrec,B₀,hB,C,hC,hCpos,hdata⟩ :=
    PParabolic.Boundary.Internal.Necessity.remainder_growth_capacity_display hn p
  refine ⟨L,Cstar,c₀,η,hL,hrec,B₀,hB,C,hC,hCpos,?_⟩
  intro T hTL hTC a R₀ ha hR₀ q hq hqbound
  have hx : ∀ j, ∃ (G : Set (PParabolic.Space n × ℝ)) (hG : IsCompact G),
      1 ≤ j → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < q j →
        let s := PParabolic.intrinsicTime j
        let ρ := PParabolic.intrinsicRadius p.val j (q j) (hq j)
        let E := T.thetaᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*s) (-2*s))
        let F := PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ
        F ⊆ interior G ∧
        G ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-9*s/2) (-3*s/2) ∧
        (∀ z ∈ G, ρ/2 ≤ PParabolic.spatialLength z.1) ∧ 0 < ρ/2 ∧
        (∀ R : ℝ, 0 < R →
          PParabolic.wholeSpaceCapacity hn p (G ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
            (hG.inter_right (isClosed_closure.prod isClosed_univ)) ha ≤
            ENNReal.ofReal (C * B₀ * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val))) ∧
        (∀ R : ℝ, 0 < R →
          (PParabolic.wholeSpaceCapacity hn p (G ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
            (hG.inter_right (isClosed_closure.prod isClosed_univ)) ha).toReal ≤
            C * B₀ * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val)) := by
    intro j
    by_cases hj : 1 ≤ j ∧ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < q j
    · obtain ⟨G,hG,hprop⟩ := hdata T hTL hTC a R₀ ha hR₀ j hj.1 (q j) (hq j)
        (hqbound j hj.1 hj.2) hj.2
      exact ⟨G,hG,fun _ _ => hprop⟩
    · exact ⟨∅,isCompact_empty,fun hj' hω => (hj ⟨hj',hω⟩).elim⟩
  choose G hG hprop using hx
  exact ⟨G,hG,hprop⟩

private theorem upper_main_staged_outer_neighborhood_family {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (hW : PParabolic.Boundary.Internal.Necessity.RemainderWaitingStatement hn p) :
    ∃ (L Cstar c₀ η : ℝ) (hL : 4 < L),
      (0 < Cstar ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < η ∧ η < 1/4 ∧
      (p.val.val < 2 → L = 8) ∧
      ∀ (q R : ℝ) (hq : 0 < q) (hR : 0 < R),
        let s := q ^ (2-p.val.val) * R ^ p.val.val
        ∀ (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K),
          K ⊆ closure (PParabolic.euclideanBall R ×ˢ Ioo (-4*s) (-2*s)) →
        ∀ (a : ℝ) (ha : 0 < a),
        ∃ hKQ : K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (8*L*R)) (-5*s) s,
        let cd : PParabolic.CapacityDatum n :=
          { radius := 8*L*R, bottom := -5*s, top := s, height := a, compactSet := K,
            radius_pos := by
              have _hLpos : 0 < L := by linarith
              positivity
            bottom_lt_top := by
              have hspos : 0 < s := by dsimp [s]; positivity
              linarith
            height_pos := ha, isCompact := hK, subset := hKQ }
        Cstar * (q*R^n) < (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p.val (Or.inr p.property) cd).toReal →
        (2 < p.val.val → ∀ x ∈ PParabolic.euclideanBall (L*R), ∀ t ∈ Icc (-s) (s/2),
          ∃ hz : (x,t) ∈ PParabolic.Capacity.cylinder cd,
            (q : EReal) ≤ PParabolic.capacitaryPotential p.val cd ⟨(x,t),hz⟩) ∧
        (p.val.val < 2 → ∀ x ∈ PParabolic.euclideanBall R, ∀ t ∈ Icc (-η*s) (η*s),
          ∃ hz : (x,t) ∈ PParabolic.Capacity.cylinder cd,
            (c₀*q : EReal) ≤ PParabolic.capacitaryPotential p.val cd ⟨(x,t),hz⟩)) ∧
    ∃ B₀ : ℝ, 0 < B₀ ∧ ∃ C : ℝ, C = 2*(4:ℝ)^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) ∧ 0 < C ∧
      ∀ (T : PParabolic.IntrinsicData n p.val), T.scale = L → T.threshold = Cstar →
      ∀ (a R₀ : ℝ) (ha : 0 < a), 0 < R₀ →
      ∀ (q : ℕ → ℝ) (hq : ∀ j, 0 < q j),
      (∀ j, 1 ≤ j → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < q j → q j < a) →
      ∃ (G : ℕ → Set (PParabolic.Space n × ℝ)) (hG : ∀ j, IsCompact (G j)),
      ∀ j, 1 ≤ j → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < q j →
        let s := PParabolic.intrinsicTime j
        let ρ := PParabolic.intrinsicRadius p.val j (q j) (hq j)
        let E := T.thetaᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*s) (-2*s))
        let F := PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ
        F ⊆ interior (G j) ∧
        G j ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-9*s/2) (-3*s/2) ∧
        (∀ z ∈ G j, ρ/2 ≤ PParabolic.spatialLength z.1) ∧ 0 < ρ/2 ∧
        (∀ R : ℝ, 0 < R →
          PParabolic.wholeSpaceCapacity hn p (G j ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
            ((hG j).inter_right (isClosed_closure.prod isClosed_univ)) ha ≤
            ENNReal.ofReal (C * B₀ * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val))) ∧
        (∀ R : ℝ, 0 < R →
          (PParabolic.wholeSpaceCapacity hn p (G j ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
            ((hG j).inter_right (isClosed_closure.prod isClosed_univ)) ha).toReal ≤
            C * B₀ * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val)) := by
  classical
  obtain ⟨L,Cstar,c₀,η,hL,hrec,B₀,hB,C,hC,hCpos,hdata,_A,_hA,_hwait⟩ := hW
  refine ⟨L,Cstar,c₀,η,hL,hrec,B₀,hB,C,hC,hCpos,?_⟩
  intro T hTL hTC a R₀ ha hR₀ q hq hqbound
  have hx : ∀ j, ∃ (G : Set (PParabolic.Space n × ℝ)) (hG : IsCompact G),
      1 ≤ j → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < q j →
        let s := PParabolic.intrinsicTime j
        let ρ := PParabolic.intrinsicRadius p.val j (q j) (hq j)
        let E := T.thetaᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*s) (-2*s))
        let F := PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ
        F ⊆ interior G ∧
        G ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-9*s/2) (-3*s/2) ∧
        (∀ z ∈ G, ρ/2 ≤ PParabolic.spatialLength z.1) ∧ 0 < ρ/2 ∧
        (∀ R : ℝ, 0 < R →
          PParabolic.wholeSpaceCapacity hn p (G ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
            (hG.inter_right (isClosed_closure.prod isClosed_univ)) ha ≤
            ENNReal.ofReal (C * B₀ * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val))) ∧
        (∀ R : ℝ, 0 < R →
          (PParabolic.wholeSpaceCapacity hn p (G ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
            (hG.inter_right (isClosed_closure.prod isClosed_univ)) ha).toReal ≤
            C * B₀ * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val)) := by
    intro j
    by_cases hj : 1 ≤ j ∧ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < q j
    · obtain ⟨G,hG,hprop⟩ := hdata T hTL hTC a R₀ ha hR₀ j hj.1 (q j) (hq j)
        (hqbound j hj.1 hj.2) hj.2
      exact ⟨G,hG,fun _ _ => hprop⟩
    · exact ⟨∅,isCompact_empty,fun hj' hω => (hj ⟨hj',hω⟩).elim⟩
  choose G hG hprop using hx
  exact ⟨G,hG,hprop⟩


/-- Assuming the waiting-time statement `hW : RemainderWaitingStatement hn p`,
there are fixed increments and source neighborhoods with the stated
structural properties. -/
private theorem upper_main_staged_fixed_neighborhoods {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (hW : PParabolic.Boundary.Internal.Necessity.RemainderWaitingStatement hn p) :
    ∃ (L Cstar c₀ η : ℝ) (hL : 4 < L),
      (0 < Cstar ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < η ∧ η < 1/4 ∧
      (p.val.val < 2 → L = 8) ∧
      ∀ (q R : ℝ) (hq : 0 < q) (hR : 0 < R),
        let s := q ^ (2-p.val.val) * R ^ p.val.val
        ∀ (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K),
          K ⊆ closure (PParabolic.euclideanBall R ×ˢ Ioo (-4*s) (-2*s)) →
        ∀ (a : ℝ) (ha : 0 < a),
        ∃ hKQ : K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (8*L*R)) (-5*s) s,
        let cd : PParabolic.CapacityDatum n :=
          { radius := 8*L*R, bottom := -5*s, top := s, height := a, compactSet := K,
            radius_pos := by
              have _hLpos : 0 < L := by linarith
              positivity
            bottom_lt_top := by
              have hspos : 0 < s := by dsimp [s]; positivity
              linarith
            height_pos := ha, isCompact := hK, subset := hKQ }
        Cstar * (q*R^n) < (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p.val (Or.inr p.property) cd).toReal →
        (2 < p.val.val → ∀ x ∈ PParabolic.euclideanBall (L*R), ∀ t ∈ Icc (-s) (s/2),
          ∃ hz : (x,t) ∈ PParabolic.Capacity.cylinder cd,
            (q : EReal) ≤ PParabolic.capacitaryPotential p.val cd ⟨(x,t),hz⟩) ∧
        (p.val.val < 2 → ∀ x ∈ PParabolic.euclideanBall R, ∀ t ∈ Icc (-η*s) (η*s),
          ∃ hz : (x,t) ∈ PParabolic.Capacity.cylinder cd,
            (c₀*q : EReal) ≤ PParabolic.capacitaryPotential p.val cd ⟨(x,t),hz⟩)) ∧
    ∃ B₀ : ℝ, 0 < B₀ ∧ ∃ C : ℝ, C = 2*(4:ℝ)^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) ∧ 0 < C ∧
      ∀ (T : PParabolic.IntrinsicData n p.val), T.scale = L → T.threshold = Cstar →
      ∀ (a R₀ : ℝ) (ha : 0 < a), 0 < R₀ → ∀ η₀ : ℝ, 0 < η₀ →
      ∃ (b : ℕ → ℝ) (hb : ∀ j, 0 < b j)
        (O G : ℕ → Set (PParabolic.Space n × ℝ)) (hO : ∀ j, IsCompact (O j))
        (hG : ∀ j, IsCompact (G j)),
      (∀ j, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j ≤ b j ∧ b j ≤ a ∧
        (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < a →
          PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < b j ∧ b j < a)) ∧
      (∀ I : Finset ℕ, (∑ j ∈ I, b j) ≤
        (∑ j ∈ I, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j) + η₀) ∧
      (    ∀ j, 1 ≤ j → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < b j →
      let ρ := PParabolic.intrinsicRadius p.val j (b j) (hb j)
      let s := PParabolic.Capacity.Necessity.dyadicTime (j : ℤ)
      let d := PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j (b j) (hb j)
      let E := T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R₀} ×ˢ Icc (-4*s) (-2*s))
      ∃ hOQ : O j ⊆ PParabolic.Capacity.cylinder d,
        PParabolic.Capacity.Internal.Necessity.innerCore E ρ ⊆ interior (O j) ∧
        (PParabolic.Capacity.Internal.Necessity.innerCore E ρ = ∅ → O j = ∅) ∧
        O j ⊆ PParabolic.euclideanBall (2*ρ) ×ˢ Ioo (-9*s/2) (-3*s/2) ∧
        let dO : PParabolic.CapacityDatum n :=
          { d with compactSet := O j, isCompact := hO j, subset := hOQ }
        (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p.val (Or.inr p.property) dO)
          (Subtype.val ⁻¹' O j) < ⊤ ∧
        ((PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p.val (Or.inr p.property) dO)
          (Subtype.val ⁻¹' O j)).toReal ≤ 2*T.threshold*(b j)*ρ^n) ∧
      (      ∀ j, 1 ≤ j → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < b j →
        let s := PParabolic.intrinsicTime j
        let ρ := PParabolic.intrinsicRadius p.val j (b j) (hb j)
        let E := T.thetaᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*s) (-2*s))
        let F := PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ
        F ⊆ interior (G j) ∧
        G j ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-9*s/2) (-3*s/2) ∧
        (∀ z ∈ G j, ρ/2 ≤ PParabolic.spatialLength z.1) ∧ 0 < ρ/2 ∧
        (∀ R : ℝ, 0 < R →
          PParabolic.wholeSpaceCapacity hn p (G j ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
            ((hG j).inter_right (isClosed_closure.prod isClosed_univ)) ha ≤
            ENNReal.ofReal (C * B₀ * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val))) ∧
        (∀ R : ℝ, 0 < R →
          (PParabolic.wholeSpaceCapacity hn p (G j ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
            ((hG j).inter_right (isClosed_closure.prod isClosed_univ)) ha).toReal ≤
            C * B₀ * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val))) := by
  classical
  obtain ⟨L,Cstar,c₀,η,hL,hrec,B₀,hB,C,hC,hCpos,houter⟩ :=
    upper_main_staged_outer_neighborhood_family hn p hW
  refine ⟨L,Cstar,c₀,η,hL,hrec,B₀,hB,C,hC,hCpos,?_⟩
  intro T hTL hTC a R₀ ha hR₀ η₀ hη₀
  obtain ⟨b,hbounds,hsum⟩ := PParabolic.Boundary.Internal.Necessity.upper_main_fixed_increments_allow_saturation hn p.val p.property T a ha η₀ hη₀
  have hb : ∀ j, 0 < b j := fun j => (hbounds j).1
  have hqa : ∀ j, b j ≤ a := fun j => (hbounds j).2.2.1
  obtain ⟨O,hO,hcore⟩ := PParabolic.Boundary.Internal.Necessity.source_core_neighborhood_family_allow_saturation hn p.val p.property T a R₀ ha b hb hqa
  have hqbound : ∀ j, 1 ≤ j → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < b j → b j < a := by
    intro j _hj hωb
    have hωa : PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < a := lt_of_lt_of_le hωb (hqa j)
    exact ((hbounds j).2.2.2 hωa).2
  obtain ⟨G,hG,houter⟩ := houter T hTL hTC a R₀ ha hR₀ b hb hqbound
  refine ⟨b,hb,O,G,hO,hG,?_,hsum,hcore,houter⟩
  intro j
  exact (hbounds j).2

/-- The two literal pieces of each compact source time band are compact. -/
private theorem source_core_remainder_compact {n : ℕ} (Θ : Set (PParabolic.Space n × ℝ))
    (hΘ : IsOpen Θ) (R₀ s ρ : ℝ) :
    let E := Θᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*s) (-2*s))
    IsCompact (PParabolic.Capacity.Internal.Necessity.innerCore E ρ) ∧ IsCompact (PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ) := by
  dsimp only
  let E : Set (PParabolic.Space n × ℝ) := Θᶜ ∩
    (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*s) (-2*s))
  have hball : IsCompact (closure (PParabolic.euclideanBall (n := n) R₀)) :=
    (PParabolic.Analysis.isBounded_euclideanBall R₀).isCompact_closure
  have hbox : IsCompact (closure (PParabolic.euclideanBall (n := n) R₀) ×ˢ Icc (-4*s) (-2*s)) :=
    hball.prod isCompact_Icc
  have hE : IsCompact E := hbox.of_isClosed_subset
    (hΘ.isClosed_compl.inter hbox.isClosed) inter_subset_right
  have hspace : Continuous (fun z : PParabolic.Space n × ℝ => PParabolic.spatialLength z.1) := by
    have hx : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
      simpa only [PParabolic.Analysis.spatialLength_eq_norm,PParabolic.HilbertVec.ofVecL_apply] using
        (PParabolic.HilbertVec.ofVecL n).continuous.norm
    exact hx.comp continuous_fst
  exact ⟨hE.inter_right (isClosed_le hspace continuous_const),
    hE.inter_right (isClosed_le continuous_const hspace)⟩

/-- Source compact pieces and their fixed neighborhoods yield one pair of
smooth obstacle families at all nonsaturated indices. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.source_fixed_obstacle_families {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp2 : 2 < p.val) (T : PParabolic.IntrinsicData n p)
    (a R₀ h : ℝ) (ha : 0 < a) (hh : 0 ≤ h)
    (b : ℕ → ℝ) (hb : ∀ j, 0 < b j) (O G : ℕ → Set (PParabolic.Space n × ℝ))
    (hsource : ∀ j, 1 ≤ j → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp2) T a ha j < b j →
      let s := PParabolic.intrinsicTime j
      let ρ := PParabolic.intrinsicRadius p j (b j) (hb j)
      let E := T.thetaᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*s) (-2*s))
      PParabolic.Capacity.Internal.Necessity.innerCore E ρ ⊆ interior (O j) ∧ PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ ⊆ interior (G j) ∧
      O j ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Icc (-9*s/2) (-3*s/2) ∧
      G j ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Icc (-9*s/2) (-3*s/2)) :
    ∃ θ ψ : ℕ → PParabolic.Space n × ℝ → ℝ, ∀ j,
      1 ≤ j → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp2) T a ha j < b j →
      let s := PParabolic.intrinsicTime j
      let ρ := PParabolic.intrinsicRadius p j (b j) (hb j)
      let E := T.thetaᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*s) (-2*s))
      (ContDiff ℝ (⊤ : ℕ∞) (θ j) ∧ HasCompactSupport (θ j) ∧
       tsupport (θ j) ⊆ O j ∧ (∀ z, 0 ≤ θ j z ∧ θ j z ≤ h) ∧
       (∀ᶠ z in 𝓝ˢ (PParabolic.Capacity.Internal.Necessity.innerCore E ρ), θ j z = h) ∧
       (∀ z ∈ tsupport (θ j), z.2 < -s)) ∧
      (ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ HasCompactSupport (ψ j) ∧
       tsupport (ψ j) ⊆ G j ∧ (∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ h) ∧
       (∀ᶠ z in 𝓝ˢ (PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ), ψ j z = h) ∧
       (∀ z ∈ tsupport (ψ j), z.2 < -s)) := by
  classical
  have hdata : ∀ j, ∃ θ ψ : PParabolic.Space n × ℝ → ℝ,
      1 ≤ j → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp2) T a ha j < b j →
      let s := PParabolic.intrinsicTime j
      let ρ := PParabolic.intrinsicRadius p j (b j) (hb j)
      let E := T.thetaᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*s) (-2*s))
      (ContDiff ℝ (⊤ : ℕ∞) θ ∧ HasCompactSupport θ ∧
       tsupport θ ⊆ O j ∧ (∀ z, 0 ≤ θ z ∧ θ z ≤ h) ∧
       (∀ᶠ z in 𝓝ˢ (PParabolic.Capacity.Internal.Necessity.innerCore E ρ), θ z = h) ∧ (∀ z ∈ tsupport θ, z.2 < -s)) ∧
      (ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧
       tsupport ψ ⊆ G j ∧ (∀ z, 0 ≤ ψ z ∧ ψ z ≤ h) ∧
       (∀ᶠ z in 𝓝ˢ (PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ), ψ z = h) ∧ (∀ z ∈ tsupport ψ, z.2 < -s)) := by
    intro j
    by_cases hc : 1 ≤ j ∧ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp2) T a ha j < b j
    · have hpiece := Wiener.Necessity.source_core_remainder_compact T.theta T.isOpen R₀ (PParabolic.intrinsicTime j)
        (PParabolic.intrinsicRadius p j (b j) (hb j))
      have hs : 0 < PParabolic.intrinsicTime j := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j (b j) (hb j)).1
      have hgeo := hsource j hc.1 hc.2
      obtain ⟨θ,hθ⟩ := PParabolic.Boundary.Internal.Necessity.restoration_core_obstacle _ _ hpiece.1 hgeo.1 _ h hs hh hgeo.2.2.1
      obtain ⟨ψ,hψ⟩ := PParabolic.Boundary.Internal.Necessity.restoration_core_obstacle _ _ hpiece.2 hgeo.2.1 _ h hs hh hgeo.2.2.2
      exact ⟨θ,ψ,fun _ _ => ⟨hθ,hψ⟩⟩
    · exact ⟨0,0,fun hj hw => (hc ⟨hj,hw⟩).elim⟩
  choose θ ψ hprop using hdata
  exact ⟨θ,ψ,hprop⟩

private theorem upper_main_staged_fixed_neighborhoods_and_obstacles {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (hW : PParabolic.Boundary.Internal.Necessity.RemainderWaitingStatement hn p) :
    ∃ (L Cstar c₀ η : ℝ) (hL : 4 < L),
      (0 < Cstar ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < η ∧ η < 1/4 ∧
      (p.val.val < 2 → L = 8) ∧
      ∀ (q R : ℝ) (hq : 0 < q) (hR : 0 < R),
        let s := q ^ (2-p.val.val) * R ^ p.val.val
        ∀ (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K),
          K ⊆ closure (PParabolic.euclideanBall R ×ˢ Ioo (-4*s) (-2*s)) →
        ∀ (a : ℝ) (ha : 0 < a),
        ∃ hKQ : K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (8*L*R)) (-5*s) s,
        let cd : PParabolic.CapacityDatum n :=
          { radius := 8*L*R, bottom := -5*s, top := s, height := a, compactSet := K,
            radius_pos := by
              have _hLpos : 0 < L := by linarith
              positivity
            bottom_lt_top := by
              have hspos : 0 < s := by dsimp [s]; positivity
              linarith
            height_pos := ha, isCompact := hK, subset := hKQ }
        Cstar * (q*R^n) < (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p.val (Or.inr p.property) cd).toReal →
        (2 < p.val.val → ∀ x ∈ PParabolic.euclideanBall (L*R), ∀ t ∈ Icc (-s) (s/2),
          ∃ hz : (x,t) ∈ PParabolic.Capacity.cylinder cd,
            (q : EReal) ≤ PParabolic.capacitaryPotential p.val cd ⟨(x,t),hz⟩) ∧
        (p.val.val < 2 → ∀ x ∈ PParabolic.euclideanBall R, ∀ t ∈ Icc (-η*s) (η*s),
          ∃ hz : (x,t) ∈ PParabolic.Capacity.cylinder cd,
            (c₀*q : EReal) ≤ PParabolic.capacitaryPotential p.val cd ⟨(x,t),hz⟩)) ∧
    ∃ B₀ : ℝ, 0 < B₀ ∧ ∃ C : ℝ, C = 2*(4:ℝ)^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) ∧ 0 < C ∧
      ∀ (T : PParabolic.IntrinsicData n p.val), T.scale = L → T.threshold = Cstar →
      ∀ (a R₀ h : ℝ) (ha : 0 < a), 0 < R₀ → 0 ≤ h → ∀ η₀ : ℝ, 0 < η₀ →
      ∃ (b : ℕ → ℝ) (hb : ∀ j, 0 < b j)
        (O G : ℕ → Set (PParabolic.Space n × ℝ)) (hO : ∀ j, IsCompact (O j))
        (hG : ∀ j, IsCompact (G j)),
      (∀ j, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j ≤ b j ∧ b j ≤ a ∧
        (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < a →
          PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < b j ∧ b j < a)) ∧
      (∀ I : Finset ℕ, (∑ j ∈ I, b j) ≤
        (∑ j ∈ I, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j) + η₀) ∧
      (    ∀ j, 1 ≤ j → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < b j →
      let ρ := PParabolic.intrinsicRadius p.val j (b j) (hb j)
      let s := PParabolic.Capacity.Necessity.dyadicTime (j : ℤ)
      let d := PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j (b j) (hb j)
      let E := T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R₀} ×ˢ Icc (-4*s) (-2*s))
      ∃ hOQ : O j ⊆ PParabolic.Capacity.cylinder d,
        PParabolic.Capacity.Internal.Necessity.innerCore E ρ ⊆ interior (O j) ∧
        (PParabolic.Capacity.Internal.Necessity.innerCore E ρ = ∅ → O j = ∅) ∧
        O j ⊆ PParabolic.euclideanBall (2*ρ) ×ˢ Ioo (-9*s/2) (-3*s/2) ∧
        let dO : PParabolic.CapacityDatum n :=
          { d with compactSet := O j, isCompact := hO j, subset := hOQ }
        (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p.val (Or.inr p.property) dO)
          (Subtype.val ⁻¹' O j) < ⊤ ∧
        ((PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p.val (Or.inr p.property) dO)
          (Subtype.val ⁻¹' O j)).toReal ≤ 2*T.threshold*(b j)*ρ^n) ∧
      (      ∀ j, 1 ≤ j → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < b j →
        let s := PParabolic.intrinsicTime j
        let ρ := PParabolic.intrinsicRadius p.val j (b j) (hb j)
        let E := T.thetaᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*s) (-2*s))
        let F := PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ
        F ⊆ interior (G j) ∧
        G j ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-9*s/2) (-3*s/2) ∧
        (∀ z ∈ G j, ρ/2 ≤ PParabolic.spatialLength z.1) ∧ 0 < ρ/2 ∧
        (∀ R : ℝ, 0 < R →
          PParabolic.wholeSpaceCapacity hn p (G j ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
            ((hG j).inter_right (isClosed_closure.prod isClosed_univ)) ha ≤
            ENNReal.ofReal (C * B₀ * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val))) ∧
        (∀ R : ℝ, 0 < R →
          (PParabolic.wholeSpaceCapacity hn p (G j ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
            ((hG j).inter_right (isClosed_closure.prod isClosed_univ)) ha).toReal ≤
            C * B₀ * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val))) ∧
      (    ∃ θ ψ : ℕ → PParabolic.Space n × ℝ → ℝ, ∀ j,
      1 ≤ j → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < b j →
      let s := PParabolic.intrinsicTime j
      let ρ := PParabolic.intrinsicRadius p.val j (b j) (hb j)
      let E := T.thetaᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*s) (-2*s))
      (ContDiff ℝ (⊤ : ℕ∞) (θ j) ∧ HasCompactSupport (θ j) ∧
       tsupport (θ j) ⊆ O j ∧ (∀ z, 0 ≤ θ j z ∧ θ j z ≤ h) ∧
       (∀ᶠ z in 𝓝ˢ (PParabolic.Capacity.Internal.Necessity.innerCore E ρ), θ j z = h) ∧
       (∀ z ∈ tsupport (θ j), z.2 < -s)) ∧
      (ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ HasCompactSupport (ψ j) ∧
       tsupport (ψ j) ⊆ G j ∧ (∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ h) ∧
       (∀ᶠ z in 𝓝ˢ (PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ), ψ j z = h) ∧
       (∀ z ∈ tsupport (ψ j), z.2 < -s))) := by
  classical
  obtain ⟨L,Cstar,c₀,η,hL,hrec,B₀,hB,C,hC,hCpos,hsetup⟩ :=
    upper_main_staged_fixed_neighborhoods hn p hW
  refine ⟨L,Cstar,c₀,η,hL,hrec,B₀,hB,C,hC,hCpos,?_⟩
  intro T hTL hTC a R₀ h ha hR₀ hh η₀ hη₀
  obtain ⟨b,hb,O,G,hO,hG,hbounds,hsum,hcore,houter⟩ :=
    hsetup T hTL hTC a R₀ ha hR₀ η₀ hη₀
  have hsource : ∀ j, 1 ≤ j → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < b j →
      let s := PParabolic.intrinsicTime j
      let ρ := PParabolic.intrinsicRadius p.val j (b j) (hb j)
      let E := T.thetaᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*s) (-2*s))
      PParabolic.Capacity.Internal.Necessity.innerCore E ρ ⊆ interior (O j) ∧ PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ ⊆ interior (G j) ∧
      O j ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Icc (-9*s/2) (-3*s/2) ∧
      G j ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Icc (-9*s/2) (-3*s/2) := by
    intro j hj hω
    obtain ⟨_hOQ,hc,_he,hband,_hfinite,_hcap⟩ := hcore j hj hω
    have hg := houter j hj hω
    have hball : closure (PParabolic.euclideanBall (n := n) R₀) = {x | PParabolic.spatialLength x ≤ R₀} :=
      PParabolic.Capacity.Internal.Capacity.closure_euclideanBall_source R₀ hR₀
    have htime : PParabolic.intrinsicTime j = PParabolic.Capacity.Necessity.dyadicTime (j : ℤ) := by simp [PParabolic.intrinsicTime,PParabolic.Capacity.Necessity.dyadicTime]
    refine ⟨?_,hg.1,?_,?_⟩
    · simpa only [hball,htime] using hc
    · intro z hz
      have ht := hband hz
      exact ⟨mem_univ _, by simpa only [htime] using ht.2.1.le,
        by simpa only [htime] using ht.2.2.le⟩
    · intro z hz
      exact ⟨mem_univ _, (hg.2.1 hz).2⟩
  obtain ⟨θ,ψ,hobs⟩ := PParabolic.Boundary.Internal.Necessity.source_fixed_obstacle_families hn p.val p.property T a R₀ h ha hh b hb O G hsource
  exact ⟨b,hb,O,G,hO,hG,hbounds,hsum,hcore,houter,θ,ψ,hobs⟩

private theorem upper_main_saturated_for_source_data {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp2 : 2 < p.val) :
    ∀ (T : PParabolic.IntrinsicData n p),
    ∀ (a R0 : ℝ) (ha : 0 < a), 0 < R0 →
    ∀ (N m : ℕ), N ≤ m → ∀ (A : ℝ), ∀ hA : 1 < A,
    let h : ℝ := a / A
    let hh : 0 < h := div_pos ha (by linarith)
    let E : ℕ → Set (PParabolic.Space n × ℝ) := fun j => T.thetaᶜ ∩
      ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
        Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime (j : ℤ)) (-2 * PParabolic.Capacity.Necessity.dyadicTime (j : ℤ)))
    let K : Set (PParabolic.Space n × ℝ) := ⋃ j ∈ Finset.Icc N m, E j
    ∃ hK : IsCompact K,
      ∀ F : PParabolic.Capacity.Necessity.WholeSpaceCompactHorizonFamily hn ⟨p,hp2⟩ K h hK hh,
        (∀ z, 0 ≤ F.potential 0 z ∧ F.potential 0 z ≤ h) ∧
        ((∃ j ∈ Finset.Icc N m, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp2) T a ha j = a) →
          F.potential 0 (0,0) ≤ min h (∑ j ∈ Finset.Icc N m,
            PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp2) T a ha j)) := by
  classical
  dsimp only
  intro T a R0 ha _hR0 N m _hNm A hA
  let E : ℕ → Set (PParabolic.Space n × ℝ) := fun j => T.thetaᶜ ∩
    ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
      Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime (j : ℤ)) (-2 * PParabolic.Capacity.Necessity.dyadicTime (j : ℤ)))
  let K : Set (PParabolic.Space n × ℝ) := ⋃ j ∈ Finset.Icc N m, E j
  obtain ⟨Ej,K',hEj,hK',_hEjcompact,hKcompact,_hfamily⟩ :=
    (PParabolic.Boundary.Internal.Necessity.necessity_cumulative_discussion_source hn p (Or.inr hp2)).1 T.theta T.isOpen R0 N m
  have hK : IsCompact K := by
    rw [hK',hEj] at hKcompact
    exact hKcompact
  refine ⟨hK, ?_⟩
  intro F
  refine ⟨F.potential_bounds 0, ?_⟩
  intro hsat
  have hω (j : ℕ) : 0 ≤ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp2) T a ha j := by
    let S := PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p (Or.inr hp2) T a ha j
    have hB : BddAbove (S ∪ {0}) := by
      refine ⟨a, ?_⟩
      rintro x (hx | hx)
      · rcases hx with ⟨_hj,_hq,hqa,_hbad⟩
        exact hqa
      · simpa only [Set.mem_singleton_iff.mp hx] using ha.le
    change 0 ≤ sSup (S ∪ {0})
    exact le_csSup hB (Or.inr (Set.mem_singleton 0))
  obtain ⟨j,hj,hja⟩ := hsat
  have hsum : a ≤ ∑ i ∈ Finset.Icc N m, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp2) T a ha i := by
    calc
      a = PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp2) T a ha j := hja.symm
      _ ≤ ∑ i ∈ Finset.Icc N m, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp2) T a ha i :=
        Finset.single_le_sum (fun i _ => hω i) hj
  have hApos : 0 < A := by linarith
  have hh_le : a / A ≤ a := by
    apply (div_le_iff₀ hApos).2
    nlinarith [ha.le]
  exact le_min ((F.potential_bounds 0 (0,0)).2)
    (((F.potential_bounds 0 (0,0)).2).trans (hh_le.trans hsum))

theorem _root_.PParabolic.Boundary.Internal.Necessity.upper_main_source_height_saturation_exists {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp2 : 2 < p.val) :
    ∀ (T : PParabolic.IntrinsicData n p),
    ∀ (a R0 : ℝ) (ha : 0 < a), 0 < R0 →
    ∀ (N m : ℕ), N ≤ m → ∀ (h : ℝ) (hh : 0 < h), h ≤ a →
    let E : ℕ → Set (PParabolic.Space n × ℝ) := fun j => T.thetaᶜ ∩
      ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
        Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime (j : ℤ)) (-2 * PParabolic.Capacity.Necessity.dyadicTime (j : ℤ)))
    let K : Set (PParabolic.Space n × ℝ) := ⋃ j ∈ Finset.Icc N m, E j
    ∃ hK : IsCompact K,
      ∃ F : PParabolic.Capacity.Necessity.WholeSpaceCompactHorizonFamily hn ⟨p,hp2⟩ K h hK hh,
        (∀ z, 0 ≤ F.potential 0 z ∧ F.potential 0 z ≤ h) ∧
        ((∃ j ∈ Finset.Icc N m, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp2) T a ha j = a) →
          F.potential 0 (0,0) ≤ min h (∑ j ∈ Finset.Icc N m,
            PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp2) T a ha j)) := by
  classical
  dsimp only
  intro T a R0 ha _hR0 N m _hNm h hh hha
  let E : ℕ → Set (PParabolic.Space n × ℝ) := fun j => T.thetaᶜ ∩
    ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
      Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime (j : ℤ)) (-2 * PParabolic.Capacity.Necessity.dyadicTime (j : ℤ)))
  let K : Set (PParabolic.Space n × ℝ) := ⋃ j ∈ Finset.Icc N m, E j
  obtain ⟨Ej,K',hEj,hK',_hEjcompact,hKcompact,_hfamily⟩ :=
    (PParabolic.Boundary.Internal.Necessity.necessity_cumulative_discussion_source hn p (Or.inr hp2)).1 T.theta T.isOpen R0 N m
  have hK : IsCompact K := by
    rw [hK',hEj] at hKcompact
    exact hKcompact
  obtain ⟨F⟩ := PParabolic.Capacity.Internal.Necessity.compact_wholeSpace_horizon_family_exists hn ⟨p,hp2⟩ K h hK hh
  refine ⟨hK, F, ?_⟩
  refine ⟨F.potential_bounds 0, ?_⟩
  intro hsat
  have hω (j : ℕ) : 0 ≤ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp2) T a ha j := by
    let S := PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p (Or.inr hp2) T a ha j
    have hB : BddAbove (S ∪ {0}) := by
      refine ⟨a, ?_⟩
      rintro x (hx | hx)
      · rcases hx with ⟨_hj,_hq,hqa,_hbad⟩
        exact hqa
      · simpa only [Set.mem_singleton_iff.mp hx] using ha.le
    change 0 ≤ sSup (S ∪ {0})
    exact le_csSup hB (Or.inr (Set.mem_singleton 0))
  obtain ⟨j,hj,hja⟩ := hsat
  have hsum : a ≤ ∑ i ∈ Finset.Icc N m, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp2) T a ha i := by
    calc
      a = PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp2) T a ha j := hja.symm
      _ ≤ ∑ i ∈ Finset.Icc N m, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp2) T a ha i :=
        Finset.single_le_sum (fun i _ => hω i) hj
  exact le_min ((F.potential_bounds 0 (0,0)).2)
    (((F.potential_bounds 0 (0,0)).2).trans (hha.trans hsum))

private theorem upper_main_staged_source_family_and_potential {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (hW : PParabolic.Boundary.Internal.Necessity.RemainderWaitingStatement hn p) :
    ∃ (L Cstar c₀ η : ℝ) (hL : 4 < L),
      (0 < Cstar ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < η ∧ η < 1/4 ∧
      (p.val.val < 2 → L = 8) ∧
      ∀ (q R : ℝ) (hq : 0 < q) (hR : 0 < R),
        let s := q ^ (2-p.val.val) * R ^ p.val.val
        ∀ (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K),
          K ⊆ closure (PParabolic.euclideanBall R ×ˢ Ioo (-4*s) (-2*s)) →
        ∀ (a : ℝ) (ha : 0 < a),
        ∃ hKQ : K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (8*L*R)) (-5*s) s,
        let cd : PParabolic.CapacityDatum n :=
          { radius := 8*L*R, bottom := -5*s, top := s, height := a, compactSet := K,
            radius_pos := by
              have _hLpos : 0 < L := by linarith
              positivity
            bottom_lt_top := by
              have hspos : 0 < s := by dsimp [s]; positivity
              linarith
            height_pos := ha, isCompact := hK, subset := hKQ }
        Cstar * (q*R^n) < (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p.val (Or.inr p.property) cd).toReal →
        (2 < p.val.val → ∀ x ∈ PParabolic.euclideanBall (L*R), ∀ t ∈ Icc (-s) (s/2),
          ∃ hz : (x,t) ∈ PParabolic.Capacity.cylinder cd,
            (q : EReal) ≤ PParabolic.capacitaryPotential p.val cd ⟨(x,t),hz⟩) ∧
        (p.val.val < 2 → ∀ x ∈ PParabolic.euclideanBall R, ∀ t ∈ Icc (-η*s) (η*s),
          ∃ hz : (x,t) ∈ PParabolic.Capacity.cylinder cd,
            (c₀*q : EReal) ≤ PParabolic.capacitaryPotential p.val cd ⟨(x,t),hz⟩)) ∧
    ∃ B₀ : ℝ, 0 < B₀ ∧ ∃ C : ℝ, C = 2*(4:ℝ)^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) ∧ 0 < C ∧
      ∀ (T : PParabolic.IntrinsicData n p.val), T.scale = L → T.threshold = Cstar →
      ∀ (a R₀ h : ℝ) (ha : 0 < a), 0 < R₀ → ∀ (hh : 0 < h), h ≤ a → ∀ η₀ : ℝ, 0 < η₀ →
      ∃ (b : ℕ → ℝ) (hb : ∀ j, 0 < b j)
        (O G : ℕ → Set (PParabolic.Space n × ℝ)) (hO : ∀ j, IsCompact (O j))
        (hG : ∀ j, IsCompact (G j)),
      (∀ j, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j ≤ b j ∧ b j ≤ a ∧
        (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < a →
          PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < b j ∧ b j < a)) ∧
      (∀ I : Finset ℕ, (∑ j ∈ I, b j) ≤
        (∑ j ∈ I, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j) + η₀) ∧
      (    ∀ j, 1 ≤ j → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < b j →
      let ρ := PParabolic.intrinsicRadius p.val j (b j) (hb j)
      let s := PParabolic.Capacity.Necessity.dyadicTime (j : ℤ)
      let d := PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j (b j) (hb j)
      let E := T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R₀} ×ˢ Icc (-4*s) (-2*s))
      ∃ hOQ : O j ⊆ PParabolic.Capacity.cylinder d,
        PParabolic.Capacity.Internal.Necessity.innerCore E ρ ⊆ interior (O j) ∧
        (PParabolic.Capacity.Internal.Necessity.innerCore E ρ = ∅ → O j = ∅) ∧
        O j ⊆ PParabolic.euclideanBall (2*ρ) ×ˢ Ioo (-9*s/2) (-3*s/2) ∧
        let dO : PParabolic.CapacityDatum n :=
          { d with compactSet := O j, isCompact := hO j, subset := hOQ }
        (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p.val (Or.inr p.property) dO)
          (Subtype.val ⁻¹' O j) < ⊤ ∧
        ((PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p.val (Or.inr p.property) dO)
          (Subtype.val ⁻¹' O j)).toReal ≤ 2*T.threshold*(b j)*ρ^n) ∧
      (      ∀ j, 1 ≤ j → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < b j →
        let s := PParabolic.intrinsicTime j
        let ρ := PParabolic.intrinsicRadius p.val j (b j) (hb j)
        let E := T.thetaᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*s) (-2*s))
        let F := PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ
        F ⊆ interior (G j) ∧
        G j ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-9*s/2) (-3*s/2) ∧
        (∀ z ∈ G j, ρ/2 ≤ PParabolic.spatialLength z.1) ∧ 0 < ρ/2 ∧
        (∀ R : ℝ, 0 < R →
          PParabolic.wholeSpaceCapacity hn p (G j ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
            ((hG j).inter_right (isClosed_closure.prod isClosed_univ)) ha ≤
            ENNReal.ofReal (C * B₀ * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val))) ∧
        (∀ R : ℝ, 0 < R →
          (PParabolic.wholeSpaceCapacity hn p (G j ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
            ((hG j).inter_right (isClosed_closure.prod isClosed_univ)) ha).toReal ≤
            C * B₀ * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val))) ∧
      (    ∃ θ ψ : ℕ → PParabolic.Space n × ℝ → ℝ, ∀ j,
      1 ≤ j → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < b j →
      let s := PParabolic.intrinsicTime j
      let ρ := PParabolic.intrinsicRadius p.val j (b j) (hb j)
      let E := T.thetaᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*s) (-2*s))
      (ContDiff ℝ (⊤ : ℕ∞) (θ j) ∧ HasCompactSupport (θ j) ∧
       tsupport (θ j) ⊆ O j ∧ (∀ z, 0 ≤ θ j z ∧ θ j z ≤ h) ∧
       (∀ᶠ z in 𝓝ˢ (PParabolic.Capacity.Internal.Necessity.innerCore E ρ), θ j z = h) ∧
       (∀ z ∈ tsupport (θ j), z.2 < -s)) ∧
      (ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ HasCompactSupport (ψ j) ∧
       tsupport (ψ j) ⊆ G j ∧ (∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ h) ∧
       (∀ᶠ z in 𝓝ˢ (PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ), ψ j z = h) ∧
       (∀ z ∈ tsupport (ψ j), z.2 < -s))) ∧
      (    ∀ (N m : ℕ), N ≤ m →
    let E : ℕ → Set (PParabolic.Space n × ℝ) := fun j => T.thetaᶜ ∩
      ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R₀} ×ˢ
        Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime (j : ℤ)) (-2 * PParabolic.Capacity.Necessity.dyadicTime (j : ℤ)))
    let K : Set (PParabolic.Space n × ℝ) := ⋃ j ∈ Finset.Icc N m, E j
    ∃ hK : IsCompact K,
      ∃ F : PParabolic.Capacity.Necessity.WholeSpaceCompactHorizonFamily hn p K h hK hh,
        (∀ z, 0 ≤ F.potential 0 z ∧ F.potential 0 z ≤ h) ∧
        ((∃ j ∈ Finset.Icc N m, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j = a) →
          F.potential 0 (0,0) ≤ min h (∑ j ∈ Finset.Icc N m,
            PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j))) := by
  classical
  obtain ⟨L,Cstar,c₀,η,hL,hrec,B₀,hB,C,hC,hCpos,hsetup⟩ :=
    upper_main_staged_fixed_neighborhoods hn p hW
  refine ⟨L,Cstar,c₀,η,hL,hrec,B₀,hB,C,hC,hCpos,?_⟩
  intro T hTL hTC a R₀ h ha hR₀ hpos hha η₀ hη₀
  have hh : 0 ≤ h := hpos.le
  obtain ⟨b,hb,O,G,hO,hG,hbounds,hsum,hcore,houter⟩ :=
    hsetup T hTL hTC a R₀ ha hR₀ η₀ hη₀
  have hsource : ∀ j, 1 ≤ j → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < b j →
      let s := PParabolic.intrinsicTime j
      let ρ := PParabolic.intrinsicRadius p.val j (b j) (hb j)
      let E := T.thetaᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*s) (-2*s))
      PParabolic.Capacity.Internal.Necessity.innerCore E ρ ⊆ interior (O j) ∧ PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ ⊆ interior (G j) ∧
      O j ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Icc (-9*s/2) (-3*s/2) ∧
      G j ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Icc (-9*s/2) (-3*s/2) := by
    intro j hj hω
    obtain ⟨_hOQ,hc,_he,hband,_hfinite,_hcap⟩ := hcore j hj hω
    have hg := houter j hj hω
    have hball : closure (PParabolic.euclideanBall (n := n) R₀) = {x | PParabolic.spatialLength x ≤ R₀} :=
      PParabolic.Capacity.Internal.Capacity.closure_euclideanBall_source R₀ hR₀
    have htime : PParabolic.intrinsicTime j = PParabolic.Capacity.Necessity.dyadicTime (j : ℤ) := by simp [PParabolic.intrinsicTime,PParabolic.Capacity.Necessity.dyadicTime]
    refine ⟨?_,hg.1,?_,?_⟩
    · simpa only [hball,htime] using hc
    · intro z hz
      have ht := hband hz
      exact ⟨mem_univ _, by simpa only [htime] using ht.2.1.le,
        by simpa only [htime] using ht.2.2.le⟩
    · intro z hz
      exact ⟨mem_univ _, (hg.2.1 hz).2⟩
  obtain ⟨θ,ψ,hobs⟩ := PParabolic.Boundary.Internal.Necessity.source_fixed_obstacle_families hn p.val p.property T a R₀ h ha hh b hb O G hsource
  refine ⟨b,hb,O,G,hO,hG,hbounds,hsum,hcore,houter,⟨θ,ψ,hobs⟩,?_⟩
  intro N m hNm
  exact PParabolic.Boundary.Internal.Necessity.upper_main_source_height_saturation_exists hn p.val p.property T a R₀ ha hR₀ N m hNm h hpos hha

private theorem upper_main_outer_for_fixed_reception {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (L Cstar B₀ C : ℝ)
    (hdata : ∀ (T : PParabolic.IntrinsicData n p.val), T.scale = L → T.threshold = Cstar →
      ∀ (a R₀ : ℝ) (ha : 0 < a) (_hR₀ : 0 < R₀) (j : ℕ), 1 ≤ j →
      ∀ (q : ℝ) (hq : 0 < q), q < a →
        PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < q →
        let s := PParabolic.intrinsicTime j
        let ρ := PParabolic.intrinsicRadius p.val j q hq
        let E := T.thetaᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*s) (-2*s))
        let F := PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ
        ∃ (G : Set (PParabolic.Space n × ℝ)) (hG : IsCompact G),
          F ⊆ interior G ∧
          G ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-9*s/2) (-3*s/2) ∧
          (∀ z ∈ G, ρ/2 ≤ PParabolic.spatialLength z.1) ∧ 0 < ρ/2 ∧
          (∀ R : ℝ, 0 < R →
            PParabolic.wholeSpaceCapacity hn p (G ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
              (hG.inter_right (isClosed_closure.prod isClosed_univ)) ha ≤
              ENNReal.ofReal (C * B₀ * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val))) ∧
          (∀ R : ℝ, 0 < R →
            (PParabolic.wholeSpaceCapacity hn p (G ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
              (hG.inter_right (isClosed_closure.prod isClosed_univ)) ha).toReal ≤
              C * B₀ * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val))) :
      ∀ (T : PParabolic.IntrinsicData n p.val), T.scale = L → T.threshold = Cstar →
      ∀ (a R₀ : ℝ) (ha : 0 < a), 0 < R₀ →
      ∀ (q : ℕ → ℝ) (hq : ∀ j, 0 < q j),
      (∀ j, 1 ≤ j → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < q j → q j < a) →
      ∃ (G : ℕ → Set (PParabolic.Space n × ℝ)) (hG : ∀ j, IsCompact (G j)),
      ∀ j, 1 ≤ j → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < q j →
        let s := PParabolic.intrinsicTime j
        let ρ := PParabolic.intrinsicRadius p.val j (q j) (hq j)
        let E := T.thetaᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*s) (-2*s))
        let F := PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ
        F ⊆ interior (G j) ∧
        G j ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-9*s/2) (-3*s/2) ∧
        (∀ z ∈ G j, ρ/2 ≤ PParabolic.spatialLength z.1) ∧ 0 < ρ/2 ∧
        (∀ R : ℝ, 0 < R →
          PParabolic.wholeSpaceCapacity hn p (G j ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
            ((hG j).inter_right (isClosed_closure.prod isClosed_univ)) ha ≤
            ENNReal.ofReal (C * B₀ * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val))) ∧
        (∀ R : ℝ, 0 < R →
          (PParabolic.wholeSpaceCapacity hn p (G j ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
            ((hG j).inter_right (isClosed_closure.prod isClosed_univ)) ha).toReal ≤
            C * B₀ * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val)) := by
  classical
  intro T hTL hTC a R₀ ha hR₀ q hq hqbound
  have hx : ∀ j, ∃ (G : Set (PParabolic.Space n × ℝ)) (hG : IsCompact G),
      1 ≤ j → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < q j →
        let s := PParabolic.intrinsicTime j
        let ρ := PParabolic.intrinsicRadius p.val j (q j) (hq j)
        let E := T.thetaᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*s) (-2*s))
        let F := PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ
        F ⊆ interior G ∧
        G ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-9*s/2) (-3*s/2) ∧
        (∀ z ∈ G, ρ/2 ≤ PParabolic.spatialLength z.1) ∧ 0 < ρ/2 ∧
        (∀ R : ℝ, 0 < R →
          PParabolic.wholeSpaceCapacity hn p (G ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
            (hG.inter_right (isClosed_closure.prod isClosed_univ)) ha ≤
            ENNReal.ofReal (C * B₀ * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val))) ∧
        (∀ R : ℝ, 0 < R →
          (PParabolic.wholeSpaceCapacity hn p (G ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
            (hG.inter_right (isClosed_closure.prod isClosed_univ)) ha).toReal ≤
            C * B₀ * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val)) := by
    intro j
    by_cases hj : 1 ≤ j ∧ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < q j
    · obtain ⟨G,hG,hprop⟩ := hdata T hTL hTC a R₀ ha hR₀ j hj.1 (q j) (hq j)
        (hqbound j hj.1 hj.2) hj.2
      exact ⟨G,hG,fun _ _ => hprop⟩
    · exact ⟨∅,isCompact_empty,fun hj' hω => (hj ⟨hj',hω⟩).elim⟩
  choose G hG hprop using hx
  exact ⟨G,hG,hprop⟩



private theorem upper_main_neighborhoods_for_fixed_reception {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (L Cstar B₀ C : ℝ)
    (hdata : ∀ (T : PParabolic.IntrinsicData n p.val), T.scale = L → T.threshold = Cstar →
      ∀ (a R₀ : ℝ) (ha : 0 < a) (_hR₀ : 0 < R₀) (j : ℕ), 1 ≤ j →
      ∀ (q : ℝ) (hq : 0 < q), q < a →
        PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < q →
        let s := PParabolic.intrinsicTime j
        let ρ := PParabolic.intrinsicRadius p.val j q hq
        let E := T.thetaᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*s) (-2*s))
        let F := PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ
        ∃ (G : Set (PParabolic.Space n × ℝ)) (hG : IsCompact G),
          F ⊆ interior G ∧
          G ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-9*s/2) (-3*s/2) ∧
          (∀ z ∈ G, ρ/2 ≤ PParabolic.spatialLength z.1) ∧ 0 < ρ/2 ∧
          (∀ R : ℝ, 0 < R →
            PParabolic.wholeSpaceCapacity hn p (G ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
              (hG.inter_right (isClosed_closure.prod isClosed_univ)) ha ≤
              ENNReal.ofReal (C * B₀ * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val))) ∧
          (∀ R : ℝ, 0 < R →
            (PParabolic.wholeSpaceCapacity hn p (G ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
              (hG.inter_right (isClosed_closure.prod isClosed_univ)) ha).toReal ≤
              C * B₀ * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val))) :
      ∀ (T : PParabolic.IntrinsicData n p.val), T.scale = L → T.threshold = Cstar →
      ∀ (a R₀ : ℝ) (ha : 0 < a), 0 < R₀ → ∀ η₀ : ℝ, 0 < η₀ →
      ∃ (b : ℕ → ℝ) (hb : ∀ j, 0 < b j)
        (O G : ℕ → Set (PParabolic.Space n × ℝ)) (hO : ∀ j, IsCompact (O j))
        (hG : ∀ j, IsCompact (G j)),
      (∀ j, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j ≤ b j ∧ b j ≤ a ∧
        (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < a →
          PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < b j ∧ b j < a)) ∧
      (∀ I : Finset ℕ, (∑ j ∈ I, b j) ≤
        (∑ j ∈ I, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j) + η₀) ∧
      (    ∀ j, 1 ≤ j → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < b j →
      let ρ := PParabolic.intrinsicRadius p.val j (b j) (hb j)
      let s := PParabolic.Capacity.Necessity.dyadicTime (j : ℤ)
      let d := PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j (b j) (hb j)
      let E := T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R₀} ×ˢ Icc (-4*s) (-2*s))
      ∃ hOQ : O j ⊆ PParabolic.Capacity.cylinder d,
        PParabolic.Capacity.Internal.Necessity.innerCore E ρ ⊆ interior (O j) ∧
        (PParabolic.Capacity.Internal.Necessity.innerCore E ρ = ∅ → O j = ∅) ∧
        O j ⊆ PParabolic.euclideanBall (2*ρ) ×ˢ Ioo (-9*s/2) (-3*s/2) ∧
        let dO : PParabolic.CapacityDatum n :=
          { d with compactSet := O j, isCompact := hO j, subset := hOQ }
        (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p.val (Or.inr p.property) dO)
          (Subtype.val ⁻¹' O j) < ⊤ ∧
        ((PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p.val (Or.inr p.property) dO)
          (Subtype.val ⁻¹' O j)).toReal ≤ 2*T.threshold*(b j)*ρ^n) ∧
      (      ∀ j, 1 ≤ j → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < b j →
        let s := PParabolic.intrinsicTime j
        let ρ := PParabolic.intrinsicRadius p.val j (b j) (hb j)
        let E := T.thetaᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*s) (-2*s))
        let F := PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ
        F ⊆ interior (G j) ∧
        G j ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-9*s/2) (-3*s/2) ∧
        (∀ z ∈ G j, ρ/2 ≤ PParabolic.spatialLength z.1) ∧ 0 < ρ/2 ∧
        (∀ R : ℝ, 0 < R →
          PParabolic.wholeSpaceCapacity hn p (G j ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
            ((hG j).inter_right (isClosed_closure.prod isClosed_univ)) ha ≤
            ENNReal.ofReal (C * B₀ * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val))) ∧
        (∀ R : ℝ, 0 < R →
          (PParabolic.wholeSpaceCapacity hn p (G j ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
            ((hG j).inter_right (isClosed_closure.prod isClosed_univ)) ha).toReal ≤
            C * B₀ * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val))) := by
  classical
  intro T hTL hTC a R₀ ha hR₀ η₀ hη₀
  obtain ⟨b,hbounds,hsum⟩ := PParabolic.Boundary.Internal.Necessity.upper_main_fixed_increments_allow_saturation hn p.val p.property T a ha η₀ hη₀
  have hb : ∀ j, 0 < b j := fun j => (hbounds j).1
  have hqa : ∀ j, b j ≤ a := fun j => (hbounds j).2.2.1
  obtain ⟨O,hO,hcore⟩ := PParabolic.Boundary.Internal.Necessity.source_core_neighborhood_family_allow_saturation hn p.val p.property T a R₀ ha b hb hqa
  have hqbound : ∀ j, 1 ≤ j → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < b j → b j < a := by
    intro j _hj hωb
    have hωa : PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < a := lt_of_lt_of_le hωb (hqa j)
    exact ((hbounds j).2.2.2 hωa).2
  obtain ⟨G,hG,houter⟩ := (upper_main_outer_for_fixed_reception hn p L Cstar B₀ C hdata) T hTL hTC a R₀ ha hR₀ b hb hqbound
  refine ⟨b,hb,O,G,hO,hG,?_,hsum,hcore,houter⟩
  intro j
  exact (hbounds j).2


private theorem upper_main_obstacles_for_fixed_reception {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (L Cstar B₀ C : ℝ)
    (hdata : ∀ (T : PParabolic.IntrinsicData n p.val), T.scale = L → T.threshold = Cstar →
      ∀ (a R₀ : ℝ) (ha : 0 < a) (_hR₀ : 0 < R₀) (j : ℕ), 1 ≤ j →
      ∀ (q : ℝ) (hq : 0 < q), q < a →
        PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < q →
        let s := PParabolic.intrinsicTime j
        let ρ := PParabolic.intrinsicRadius p.val j q hq
        let E := T.thetaᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*s) (-2*s))
        let F := PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ
        ∃ (G : Set (PParabolic.Space n × ℝ)) (hG : IsCompact G),
          F ⊆ interior G ∧
          G ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-9*s/2) (-3*s/2) ∧
          (∀ z ∈ G, ρ/2 ≤ PParabolic.spatialLength z.1) ∧ 0 < ρ/2 ∧
          (∀ R : ℝ, 0 < R →
            PParabolic.wholeSpaceCapacity hn p (G ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
              (hG.inter_right (isClosed_closure.prod isClosed_univ)) ha ≤
              ENNReal.ofReal (C * B₀ * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val))) ∧
          (∀ R : ℝ, 0 < R →
            (PParabolic.wholeSpaceCapacity hn p (G ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
              (hG.inter_right (isClosed_closure.prod isClosed_univ)) ha).toReal ≤
              C * B₀ * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val))) :
      ∀ (T : PParabolic.IntrinsicData n p.val), T.scale = L → T.threshold = Cstar →
      ∀ (a R₀ h : ℝ) (ha : 0 < a), 0 < R₀ → 0 ≤ h → ∀ η₀ : ℝ, 0 < η₀ →
      ∃ (b : ℕ → ℝ) (hb : ∀ j, 0 < b j)
        (O G : ℕ → Set (PParabolic.Space n × ℝ)) (hO : ∀ j, IsCompact (O j))
        (hG : ∀ j, IsCompact (G j)),
      (∀ j, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j ≤ b j ∧ b j ≤ a ∧
        (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < a →
          PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < b j ∧ b j < a)) ∧
      (∀ I : Finset ℕ, (∑ j ∈ I, b j) ≤
        (∑ j ∈ I, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j) + η₀) ∧
      (    ∀ j, 1 ≤ j → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < b j →
      let ρ := PParabolic.intrinsicRadius p.val j (b j) (hb j)
      let s := PParabolic.Capacity.Necessity.dyadicTime (j : ℤ)
      let d := PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j (b j) (hb j)
      let E := T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R₀} ×ˢ Icc (-4*s) (-2*s))
      ∃ hOQ : O j ⊆ PParabolic.Capacity.cylinder d,
        PParabolic.Capacity.Internal.Necessity.innerCore E ρ ⊆ interior (O j) ∧
        (PParabolic.Capacity.Internal.Necessity.innerCore E ρ = ∅ → O j = ∅) ∧
        O j ⊆ PParabolic.euclideanBall (2*ρ) ×ˢ Ioo (-9*s/2) (-3*s/2) ∧
        let dO : PParabolic.CapacityDatum n :=
          { d with compactSet := O j, isCompact := hO j, subset := hOQ }
        (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p.val (Or.inr p.property) dO)
          (Subtype.val ⁻¹' O j) < ⊤ ∧
        ((PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p.val (Or.inr p.property) dO)
          (Subtype.val ⁻¹' O j)).toReal ≤ 2*T.threshold*(b j)*ρ^n) ∧
      (      ∀ j, 1 ≤ j → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < b j →
        let s := PParabolic.intrinsicTime j
        let ρ := PParabolic.intrinsicRadius p.val j (b j) (hb j)
        let E := T.thetaᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*s) (-2*s))
        let F := PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ
        F ⊆ interior (G j) ∧
        G j ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-9*s/2) (-3*s/2) ∧
        (∀ z ∈ G j, ρ/2 ≤ PParabolic.spatialLength z.1) ∧ 0 < ρ/2 ∧
        (∀ R : ℝ, 0 < R →
          PParabolic.wholeSpaceCapacity hn p (G j ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
            ((hG j).inter_right (isClosed_closure.prod isClosed_univ)) ha ≤
            ENNReal.ofReal (C * B₀ * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val))) ∧
        (∀ R : ℝ, 0 < R →
          (PParabolic.wholeSpaceCapacity hn p (G j ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
            ((hG j).inter_right (isClosed_closure.prod isClosed_univ)) ha).toReal ≤
            C * B₀ * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val))) ∧
      (    ∃ θ ψ : ℕ → PParabolic.Space n × ℝ → ℝ, ∀ j,
      1 ≤ j → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < b j →
      let s := PParabolic.intrinsicTime j
      let ρ := PParabolic.intrinsicRadius p.val j (b j) (hb j)
      let E := T.thetaᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*s) (-2*s))
      (ContDiff ℝ (⊤ : ℕ∞) (θ j) ∧ HasCompactSupport (θ j) ∧
       tsupport (θ j) ⊆ O j ∧ (∀ z, 0 ≤ θ j z ∧ θ j z ≤ h) ∧
       (∀ᶠ z in 𝓝ˢ (PParabolic.Capacity.Internal.Necessity.innerCore E ρ), θ j z = h) ∧
       (∀ z ∈ tsupport (θ j), z.2 < -s)) ∧
      (ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ HasCompactSupport (ψ j) ∧
       tsupport (ψ j) ⊆ G j ∧ (∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ h) ∧
       (∀ᶠ z in 𝓝ˢ (PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ), ψ j z = h) ∧
       (∀ z ∈ tsupport (ψ j), z.2 < -s))) := by
  classical
  intro T hTL hTC a R₀ h ha hR₀ hh η₀ hη₀
  obtain ⟨b,hb,O,G,hO,hG,hbounds,hsum,hcore,houter⟩ :=
    (upper_main_neighborhoods_for_fixed_reception hn p L Cstar B₀ C hdata) T hTL hTC a R₀ ha hR₀ η₀ hη₀
  have hsource : ∀ j, 1 ≤ j → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < b j →
      let s := PParabolic.intrinsicTime j
      let ρ := PParabolic.intrinsicRadius p.val j (b j) (hb j)
      let E := T.thetaᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*s) (-2*s))
      PParabolic.Capacity.Internal.Necessity.innerCore E ρ ⊆ interior (O j) ∧ PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ ⊆ interior (G j) ∧
      O j ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Icc (-9*s/2) (-3*s/2) ∧
      G j ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Icc (-9*s/2) (-3*s/2) := by
    intro j hj hω
    obtain ⟨_hOQ,hc,_he,hband,_hfinite,_hcap⟩ := hcore j hj hω
    have hg := houter j hj hω
    have hball : closure (PParabolic.euclideanBall (n := n) R₀) = {x | PParabolic.spatialLength x ≤ R₀} :=
      PParabolic.Capacity.Internal.Capacity.closure_euclideanBall_source R₀ hR₀
    have htime : PParabolic.intrinsicTime j = PParabolic.Capacity.Necessity.dyadicTime (j : ℤ) := by simp [PParabolic.intrinsicTime,PParabolic.Capacity.Necessity.dyadicTime]
    refine ⟨?_,hg.1,?_,?_⟩
    · simpa only [hball,htime] using hc
    · intro z hz
      have ht := hband hz
      exact ⟨mem_univ _, by simpa only [htime] using ht.2.1.le,
        by simpa only [htime] using ht.2.2.le⟩
    · intro z hz
      exact ⟨mem_univ _, (hg.2.1 hz).2⟩
  obtain ⟨θ,ψ,hobs⟩ := PParabolic.Boundary.Internal.Necessity.source_fixed_obstacle_families hn p.val p.property T a R₀ h ha hh b hb O G hsource
  exact ⟨b,hb,O,G,hO,hG,hbounds,hsum,hcore,houter,θ,ψ,hobs⟩


private theorem upper_main_setup_for_fixed_reception {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (L Cstar B₀ C : ℝ)
    (hdata : ∀ (T : PParabolic.IntrinsicData n p.val), T.scale = L → T.threshold = Cstar →
      ∀ (a R₀ : ℝ) (ha : 0 < a) (_hR₀ : 0 < R₀) (j : ℕ), 1 ≤ j →
      ∀ (q : ℝ) (hq : 0 < q), q < a →
        PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < q →
        let s := PParabolic.intrinsicTime j
        let ρ := PParabolic.intrinsicRadius p.val j q hq
        let E := T.thetaᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*s) (-2*s))
        let F := PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ
        ∃ (G : Set (PParabolic.Space n × ℝ)) (hG : IsCompact G),
          F ⊆ interior G ∧
          G ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-9*s/2) (-3*s/2) ∧
          (∀ z ∈ G, ρ/2 ≤ PParabolic.spatialLength z.1) ∧ 0 < ρ/2 ∧
          (∀ R : ℝ, 0 < R →
            PParabolic.wholeSpaceCapacity hn p (G ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
              (hG.inter_right (isClosed_closure.prod isClosed_univ)) ha ≤
              ENNReal.ofReal (C * B₀ * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val))) ∧
          (∀ R : ℝ, 0 < R →
            (PParabolic.wholeSpaceCapacity hn p (G ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
              (hG.inter_right (isClosed_closure.prod isClosed_univ)) ha).toReal ≤
              C * B₀ * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val))) :
      ∀ (T : PParabolic.IntrinsicData n p.val), T.scale = L → T.threshold = Cstar →
      ∀ (a R₀ h : ℝ) (ha : 0 < a), 0 < R₀ → ∀ (hh : 0 < h), h ≤ a → ∀ η₀ : ℝ, 0 < η₀ →
      ∃ (b : ℕ → ℝ) (hb : ∀ j, 0 < b j)
        (O G : ℕ → Set (PParabolic.Space n × ℝ)) (hO : ∀ j, IsCompact (O j))
        (hG : ∀ j, IsCompact (G j)),
      (∀ j, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j ≤ b j ∧ b j ≤ a ∧
        (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < a →
          PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < b j ∧ b j < a)) ∧
      (∀ I : Finset ℕ, (∑ j ∈ I, b j) ≤
        (∑ j ∈ I, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j) + η₀) ∧
      (    ∀ j, 1 ≤ j → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < b j →
      let ρ := PParabolic.intrinsicRadius p.val j (b j) (hb j)
      let s := PParabolic.Capacity.Necessity.dyadicTime (j : ℤ)
      let d := PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j (b j) (hb j)
      let E := T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R₀} ×ˢ Icc (-4*s) (-2*s))
      ∃ hOQ : O j ⊆ PParabolic.Capacity.cylinder d,
        PParabolic.Capacity.Internal.Necessity.innerCore E ρ ⊆ interior (O j) ∧
        (PParabolic.Capacity.Internal.Necessity.innerCore E ρ = ∅ → O j = ∅) ∧
        O j ⊆ PParabolic.euclideanBall (2*ρ) ×ˢ Ioo (-9*s/2) (-3*s/2) ∧
        let dO : PParabolic.CapacityDatum n :=
          { d with compactSet := O j, isCompact := hO j, subset := hOQ }
        (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p.val (Or.inr p.property) dO)
          (Subtype.val ⁻¹' O j) < ⊤ ∧
        ((PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p.val (Or.inr p.property) dO)
          (Subtype.val ⁻¹' O j)).toReal ≤ 2*T.threshold*(b j)*ρ^n) ∧
      (      ∀ j, 1 ≤ j → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < b j →
        let s := PParabolic.intrinsicTime j
        let ρ := PParabolic.intrinsicRadius p.val j (b j) (hb j)
        let E := T.thetaᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*s) (-2*s))
        let F := PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ
        F ⊆ interior (G j) ∧
        G j ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-9*s/2) (-3*s/2) ∧
        (∀ z ∈ G j, ρ/2 ≤ PParabolic.spatialLength z.1) ∧ 0 < ρ/2 ∧
        (∀ R : ℝ, 0 < R →
          PParabolic.wholeSpaceCapacity hn p (G j ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
            ((hG j).inter_right (isClosed_closure.prod isClosed_univ)) ha ≤
            ENNReal.ofReal (C * B₀ * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val))) ∧
        (∀ R : ℝ, 0 < R →
          (PParabolic.wholeSpaceCapacity hn p (G j ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
            ((hG j).inter_right (isClosed_closure.prod isClosed_univ)) ha).toReal ≤
            C * B₀ * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val))) ∧
      (    ∃ θ ψ : ℕ → PParabolic.Space n × ℝ → ℝ, ∀ j,
      1 ≤ j → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < b j →
      let s := PParabolic.intrinsicTime j
      let ρ := PParabolic.intrinsicRadius p.val j (b j) (hb j)
      let E := T.thetaᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*s) (-2*s))
      (ContDiff ℝ (⊤ : ℕ∞) (θ j) ∧ HasCompactSupport (θ j) ∧
       tsupport (θ j) ⊆ O j ∧ (∀ z, 0 ≤ θ j z ∧ θ j z ≤ h) ∧
       (∀ᶠ z in 𝓝ˢ (PParabolic.Capacity.Internal.Necessity.innerCore E ρ), θ j z = h) ∧
       (∀ z ∈ tsupport (θ j), z.2 < -s)) ∧
      (ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ HasCompactSupport (ψ j) ∧
       tsupport (ψ j) ⊆ G j ∧ (∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ h) ∧
       (∀ᶠ z in 𝓝ˢ (PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ), ψ j z = h) ∧
       (∀ z ∈ tsupport (ψ j), z.2 < -s))) ∧
      (    ∀ (N m : ℕ), N ≤ m →
    let E : ℕ → Set (PParabolic.Space n × ℝ) := fun j => T.thetaᶜ ∩
      ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R₀} ×ˢ
        Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime (j : ℤ)) (-2 * PParabolic.Capacity.Necessity.dyadicTime (j : ℤ)))
    let K : Set (PParabolic.Space n × ℝ) := ⋃ j ∈ Finset.Icc N m, E j
    ∃ hK : IsCompact K,
      ∃ F : PParabolic.Capacity.Necessity.WholeSpaceCompactHorizonFamily hn p K h hK hh,
        (∀ z, 0 ≤ F.potential 0 z ∧ F.potential 0 z ≤ h) ∧
        ((∃ j ∈ Finset.Icc N m, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j = a) →
          F.potential 0 (0,0) ≤ min h (∑ j ∈ Finset.Icc N m,
            PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j))) := by
  classical
  intro T hTL hTC a R₀ h ha hR₀ hpos hha η₀ hη₀
  have hh : 0 ≤ h := hpos.le
  obtain ⟨b,hb,O,G,hO,hG,hbounds,hsum,hcore,houter⟩ :=
    (upper_main_neighborhoods_for_fixed_reception hn p L Cstar B₀ C hdata) T hTL hTC a R₀ ha hR₀ η₀ hη₀
  have hsource : ∀ j, 1 ≤ j → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < b j →
      let s := PParabolic.intrinsicTime j
      let ρ := PParabolic.intrinsicRadius p.val j (b j) (hb j)
      let E := T.thetaᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*s) (-2*s))
      PParabolic.Capacity.Internal.Necessity.innerCore E ρ ⊆ interior (O j) ∧ PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ ⊆ interior (G j) ∧
      O j ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Icc (-9*s/2) (-3*s/2) ∧
      G j ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Icc (-9*s/2) (-3*s/2) := by
    intro j hj hω
    obtain ⟨_hOQ,hc,_he,hband,_hfinite,_hcap⟩ := hcore j hj hω
    have hg := houter j hj hω
    have hball : closure (PParabolic.euclideanBall (n := n) R₀) = {x | PParabolic.spatialLength x ≤ R₀} :=
      PParabolic.Capacity.Internal.Capacity.closure_euclideanBall_source R₀ hR₀
    have htime : PParabolic.intrinsicTime j = PParabolic.Capacity.Necessity.dyadicTime (j : ℤ) := by simp [PParabolic.intrinsicTime,PParabolic.Capacity.Necessity.dyadicTime]
    refine ⟨?_,hg.1,?_,?_⟩
    · simpa only [hball,htime] using hc
    · intro z hz
      have ht := hband hz
      exact ⟨mem_univ _, by simpa only [htime] using ht.2.1.le,
        by simpa only [htime] using ht.2.2.le⟩
    · intro z hz
      exact ⟨mem_univ _, (hg.2.1 hz).2⟩
  obtain ⟨θ,ψ,hobs⟩ := PParabolic.Boundary.Internal.Necessity.source_fixed_obstacle_families hn p.val p.property T a R₀ h ha hh b hb O G hsource
  refine ⟨b,hb,O,G,hO,hG,hbounds,hsum,hcore,houter,⟨θ,ψ,hobs⟩,?_⟩
  intro N m hNm
  exact PParabolic.Boundary.Internal.Necessity.upper_main_source_height_saturation_exists hn p.val p.property T a R₀ ha hR₀ N m hNm h hpos hha

/-- The source paragraph with its structural waiting height and a single
family of increments, neighborhoods and obstacles for all finite tails. -/
private theorem upper_main_fixed_source_setup {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) :
    ∃ (L Cstar c₀ η : ℝ) (hL : 4 < L),
      (0 < Cstar ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < η ∧ η < 1/4 ∧
      (p.val.val < 2 → L = 8) ∧
      ∀ (q R : ℝ) (hq : 0 < q) (hR : 0 < R),
        let s := q ^ (2-p.val.val) * R ^ p.val.val
        ∀ (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K),
          K ⊆ closure (PParabolic.euclideanBall R ×ˢ Ioo (-4*s) (-2*s)) →
        ∀ (a : ℝ) (ha : 0 < a),
        ∃ hKQ : K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (8*L*R)) (-5*s) s,
        let cd : PParabolic.CapacityDatum n :=
          { radius := 8*L*R, bottom := -5*s, top := s, height := a, compactSet := K,
            radius_pos := by
              have _hLpos : 0 < L := by linarith
              positivity
            bottom_lt_top := by
              have hspos : 0 < s := by dsimp [s]; positivity
              linarith
            height_pos := ha, isCompact := hK, subset := hKQ }
        Cstar * (q*R^n) < (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p.val (Or.inr p.property) cd).toReal →
        (2 < p.val.val → ∀ x ∈ PParabolic.euclideanBall (L*R), ∀ t ∈ Icc (-s) (s/2),
          ∃ hz : (x,t) ∈ PParabolic.Capacity.cylinder cd,
            (q : EReal) ≤ PParabolic.capacitaryPotential p.val cd ⟨(x,t),hz⟩) ∧
        (p.val.val < 2 → ∀ x ∈ PParabolic.euclideanBall R, ∀ t ∈ Icc (-η*s) (η*s),
          ∃ hz : (x,t) ∈ PParabolic.Capacity.cylinder cd,
            (c₀*q : EReal) ≤ PParabolic.capacitaryPotential p.val cd ⟨(x,t),hz⟩)) ∧
    ∃ B₀ : ℝ, 0 < B₀ ∧ ∃ C : ℝ, C = 2*(4:ℝ)^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) ∧ 0 < C ∧
      (∀ (T : PParabolic.IntrinsicData n p.val), T.scale = L → T.threshold = Cstar →
      ∀ (a R₀ : ℝ) (ha : 0 < a) (_hR₀ : 0 < R₀) (j : ℕ), 1 ≤ j →
      ∀ (q : ℝ) (hq : 0 < q), q < a →
        PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < q →
        let s := PParabolic.intrinsicTime j
        let ρ := PParabolic.intrinsicRadius p.val j q hq
        let E := T.thetaᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*s) (-2*s))
        let F := PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ
        ∃ (G : Set (PParabolic.Space n × ℝ)) (hG : IsCompact G),
          F ⊆ interior G ∧
          G ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-9*s/2) (-3*s/2) ∧
          (∀ z ∈ G, ρ/2 ≤ PParabolic.spatialLength z.1) ∧ 0 < ρ/2 ∧
          (∀ R : ℝ, 0 < R →
            PParabolic.wholeSpaceCapacity hn p (G ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
              (hG.inter_right (isClosed_closure.prod isClosed_univ)) ha ≤
              ENNReal.ofReal (C * B₀ * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val))) ∧
          (∀ R : ℝ, 0 < R →
            (PParabolic.wholeSpaceCapacity hn p (G ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
              (hG.inter_right (isClosed_closure.prod isClosed_univ)) ha).toReal ≤
              C * B₀ * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val))) ∧
    ∃ (A : ℝ) (hA : 1 < A),
    (    ∀ (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ) (hbΘ : Bornology.IsBounded Θ)
      (hzero : (0 : PParabolic.Space n × ℝ) ∈ frontier Θ)
      (hC : 0 < Cstar) (hLs : p.val.val < 2 → L = 8),
    let T : PParabolic.IntrinsicData n p.val := ⟨Θ,L,Cstar,hΘ,hbΘ,hzero,hL,hC,hLs⟩
    ∀ (a R₀ : ℝ) (ha : 0 < a), 0 < R₀ →
      ∀ (I : Finset ℕ), (∀ j ∈ I, 1 ≤ j) →
      ∀ (q : ℕ → ℝ) (hq : ∀ j, 0 < q j),
      (∀ j ∈ I, q j < a ∧ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < q j) →
      let F : ℕ → Set (PParabolic.Space n × ℝ) := fun j =>
        PParabolic.Capacity.Internal.Necessity.outerRemainder (Θᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ
          Icc (-4 * PParabolic.intrinsicTime j) (-2 * PParabolic.intrinsicTime j)))
          (PParabolic.intrinsicRadius p.val j (q j) (hq j))
      let h := a / A
      ∀ (G : ℕ → Set (PParabolic.Space n × ℝ))
        (hG : ∀ j, IsCompact (G j)),
      (∀ j ∈ I, F j ⊆ interior (G j)) →
      (∀ j ∈ I, G j ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ
        Icc (-(9/2:ℝ)*PParabolic.intrinsicTime j) (-(3/2:ℝ)*PParabolic.intrinsicTime j)) →
      (∀ j ∈ I, ∃ r : ℝ, 0 < r ∧ ∀ z ∈ G j, r ≤ PParabolic.spatialLength z.1) →
      (∀ j ∈ I, ∀ R, 0 < R →
        PParabolic.wholeSpaceCapacity hn p (G j ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
          ((hG j).inter_right (isClosed_closure.prod isClosed_univ)) ha ≤
          ENNReal.ofReal ((C * B₀) * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) *
            (PParabolic.intrinsicTime j)^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val))) →
      ∀ ψi : ℕ → PParabolic.Space n × ℝ → ℝ,
      (∀ j ∈ I, ContDiff ℝ (⊤ : ℕ∞) (ψi j)) →
      (∀ j ∈ I, ∀ z, 0 ≤ ψi j z ∧ ψi j z ≤ h) →
      (∀ j ∈ I, ∃ O, IsOpen O ∧ F j ⊆ O ∧ EqOn (ψi j) (fun _ => h) O) →
      (∀ j ∈ I, tsupport (ψi j) ⊆ G j) →
        let ψ : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψi else 0
        let H : ℝ := if I.Nonempty then h else 0
        ∃ b t₁ t₂ : ℝ, b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < 0 ∧
          tsupport ψ ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc t₁ t₂ ∧
          ∃ U : PParabolic.Space n × ℝ → ℝ,
            (∀ T : ℝ,
              let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val
                (3*R₀) H b (max T t₂ + 1) + 3
              ∀ z, z.2 ≤ T → U z = if z.2 ≤ b then 0 else
                (PParabolic.euclideanBall L).indicator
                  (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val
                    (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,z.2)).toReal) z.1) ∧
            U (0,0) = 0 ∧ (∀ z, U z ≤ h) ∧
            ∀ j ∈ I, ∃ O, IsOpen O ∧ F j ⊆ O ∧ EqOn U (fun _ => h) O) ∧
    (      ∀ (T : PParabolic.IntrinsicData n p.val), T.scale = L → T.threshold = Cstar →
      ∀ (a R₀ : ℝ) (ha : 0 < a), 0 < R₀ →
      let h := a/A
      let hh : 0 < h := div_pos ha (by linarith)
      ∀ η₀ : ℝ, 0 < η₀ →
      ∃ (b : ℕ → ℝ) (hb : ∀ j, 0 < b j)
        (O G : ℕ → Set (PParabolic.Space n × ℝ)) (hO : ∀ j, IsCompact (O j))
        (hG : ∀ j, IsCompact (G j)),
      (∀ j, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j ≤ b j ∧ b j ≤ a ∧
        (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < a →
          PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < b j ∧ b j < a)) ∧
      (∀ I : Finset ℕ, (∑ j ∈ I, b j) ≤
        (∑ j ∈ I, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j) + η₀) ∧
      (    ∀ j, 1 ≤ j → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < b j →
      let ρ := PParabolic.intrinsicRadius p.val j (b j) (hb j)
      let s := PParabolic.Capacity.Necessity.dyadicTime (j : ℤ)
      let d := PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j (b j) (hb j)
      let E := T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R₀} ×ˢ Icc (-4*s) (-2*s))
      ∃ hOQ : O j ⊆ PParabolic.Capacity.cylinder d,
        PParabolic.Capacity.Internal.Necessity.innerCore E ρ ⊆ interior (O j) ∧
        (PParabolic.Capacity.Internal.Necessity.innerCore E ρ = ∅ → O j = ∅) ∧
        O j ⊆ PParabolic.euclideanBall (2*ρ) ×ˢ Ioo (-9*s/2) (-3*s/2) ∧
        let dO : PParabolic.CapacityDatum n :=
          { d with compactSet := O j, isCompact := hO j, subset := hOQ }
        (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p.val (Or.inr p.property) dO)
          (Subtype.val ⁻¹' O j) < ⊤ ∧
        ((PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p.val (Or.inr p.property) dO)
          (Subtype.val ⁻¹' O j)).toReal ≤ 2*T.threshold*(b j)*ρ^n) ∧
      (      ∀ j, 1 ≤ j → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < b j →
        let s := PParabolic.intrinsicTime j
        let ρ := PParabolic.intrinsicRadius p.val j (b j) (hb j)
        let E := T.thetaᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*s) (-2*s))
        let F := PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ
        F ⊆ interior (G j) ∧
        G j ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-9*s/2) (-3*s/2) ∧
        (∀ z ∈ G j, ρ/2 ≤ PParabolic.spatialLength z.1) ∧ 0 < ρ/2 ∧
        (∀ R : ℝ, 0 < R →
          PParabolic.wholeSpaceCapacity hn p (G j ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
            ((hG j).inter_right (isClosed_closure.prod isClosed_univ)) ha ≤
            ENNReal.ofReal (C * B₀ * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val))) ∧
        (∀ R : ℝ, 0 < R →
          (PParabolic.wholeSpaceCapacity hn p (G j ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
            ((hG j).inter_right (isClosed_closure.prod isClosed_univ)) ha).toReal ≤
            C * B₀ * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val))) ∧
      (    ∃ θ ψ : ℕ → PParabolic.Space n × ℝ → ℝ, ∀ j,
      1 ≤ j → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < b j →
      let s := PParabolic.intrinsicTime j
      let ρ := PParabolic.intrinsicRadius p.val j (b j) (hb j)
      let E := T.thetaᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*s) (-2*s))
      (ContDiff ℝ (⊤ : ℕ∞) (θ j) ∧ HasCompactSupport (θ j) ∧
       tsupport (θ j) ⊆ O j ∧ (∀ z, 0 ≤ θ j z ∧ θ j z ≤ h) ∧
       (∀ᶠ z in 𝓝ˢ (PParabolic.Capacity.Internal.Necessity.innerCore E ρ), θ j z = h) ∧
       (∀ z ∈ tsupport (θ j), z.2 < -s)) ∧
      (ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ HasCompactSupport (ψ j) ∧
       tsupport (ψ j) ⊆ G j ∧ (∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ h) ∧
       (∀ᶠ z in 𝓝ˢ (PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ), ψ j z = h) ∧
       (∀ z ∈ tsupport (ψ j), z.2 < -s))) ∧
      (    ∀ (N m : ℕ), N ≤ m →
    let E : ℕ → Set (PParabolic.Space n × ℝ) := fun j => T.thetaᶜ ∩
      ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R₀} ×ˢ
        Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime (j : ℤ)) (-2 * PParabolic.Capacity.Necessity.dyadicTime (j : ℤ)))
    let K : Set (PParabolic.Space n × ℝ) := ⋃ j ∈ Finset.Icc N m, E j
    ∃ hK : IsCompact K,
      ∃ F : PParabolic.Capacity.Necessity.WholeSpaceCompactHorizonFamily hn p K h hK hh,
        (∀ z, 0 ≤ F.potential 0 z ∧ F.potential 0 z ≤ h) ∧
        ((∃ j ∈ Finset.Icc N m, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j = a) →
          F.potential 0 (0,0) ≤ min h (∑ j ∈ Finset.Icc N m,
            PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j)))) := by
  obtain ⟨L,Cstar,c₀,η,hL,hrec,B₀,hB,C,hC,hCpos,hdata,A,hA,hwait⟩ :=
    PParabolic.Boundary.Necessity.remainder_waiting_to_staged_statement hn p
  refine ⟨L,Cstar,c₀,η,hL,hrec,B₀,hB,C,hC,hCpos,hdata,A,hA,hwait,?_⟩
  intro T hTL hTC a R₀ ha hR₀ h hh η₀ hη₀
  have hha : h ≤ a := div_le_self ha.le (le_of_lt hA)
  exact upper_main_setup_for_fixed_reception hn p L Cstar B₀ C hdata
    T hTL hTC a R₀ h ha hR₀ hh hha η₀ hη₀

end Wiener.Necessity
