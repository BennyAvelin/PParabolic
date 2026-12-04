/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.PotentialSingularConstruction
public import PParabolic.Boundary.Necessity.SingularLocalBudgetParagraph
public import PParabolic.Obstacle.Penalty.Necessity.ContinuousPenaltyRepresentativeUniqueness
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set Wiener Wiener.Evolution Wiener.Sufficiency Wiener.Capacity Wiener.Evolution.Penalty MeasureTheory

/-- Extend a finite family of source neighborhoods by the empty set while
preserving the measurable and geometric hypotheses of the budget theorem. -/
private theorem finite_singular_neighborhoods_extend {n : ℕ} (N M : ℕ)
    (ρ : ℕ → ℝ) (O L : ℕ → Set (PParabolic.Space n × ℝ))
    (hO : ∀ i, i ≤ M → IsCompact (O i))
    (hOt : ∀ i, i ≤ M → ∀ z ∈ O i,
      z.2 ∈ Icc (-9 * PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ) / 2)
        (-3 * PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ) / 2))
    (hL : ∀ i, i ≤ M → ∀ z ∈ L i,
      3 * ρ i / 4 < PParabolic.spatialLength z.1 ∧
      z.2 ∈ Icc (-9 * PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ) / 2)
        (-3 * PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ) / 2)) :
    let O' := fun i => if i ≤ M then O i else ∅
    let L' := fun i => if i ≤ M then L i else ∅
    (∀ i, MeasurableSet (O' i)) ∧
    (∀ i z, z ∈ O' i → z.2 ∈ Icc
      (-9 * PParabolic.Capacity.Necessity.dyadicTime (((N:ℤ)-1)+(i+1)) / 2)
      (-3 * PParabolic.Capacity.Necessity.dyadicTime (((N:ℤ)-1)+(i+1)) / 2)) ∧
    (∀ i z, z ∈ L' i → 3 * ρ i / 4 < PParabolic.spatialLength z.1) ∧
    (∀ i z, z ∈ L' i → z.2 ∈ Icc
      (-9 * PParabolic.Capacity.Necessity.dyadicTime (((N:ℤ)-1)+(i+1)) / 2)
      (-3 * PParabolic.Capacity.Necessity.dyadicTime (((N:ℤ)-1)+(i+1)) / 2)) := by
  classical
  dsimp only
  have idx (i : ℕ) : ((N:ℤ)-1)+(i+1) = ((N+i:ℕ):ℤ) := by push_cast; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i ≤ M
    · simpa [hi] using (hO i hi).isClosed.measurableSet
    · simp [hi]
  · intro i z hz
    by_cases hi : i ≤ M
    · rw [idx]
      exact hOt i hi z (by simpa [hi] using hz)
    · simp [hi] at hz
  · intro i z hz
    by_cases hi : i ≤ M
    · exact (hL i hi z (by simpa [hi] using hz)).1
    · simp [hi] at hz
  · intro i z hz
    by_cases hi : i ≤ M
    · rw [idx]
      exact (hL i hi z (by simpa [hi] using hz)).2
    · simp [hi] at hz

/-- Window containment puts every local iteration cylinder inside the
continuation domain. -/
private theorem singular_iteration_cylinders_in_continuation {n : ℕ}
    (r : ℕ → ℝ) (base : ℤ) (R b c : ℝ)
    (hwindow : ∀ k, closure (PParabolic.euclideanBall (n := n) (r k)) ×ˢ
      Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime (base+k)) (-2*PParabolic.Capacity.Necessity.dyadicTime (base+k)) ⊆
        PParabolic.euclideanBall R ×ˢ Ioo b c) :
    ∀ k, PParabolic.euclideanBall (n := n) (r k) ×ˢ
      Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime (base+k)) (-2*PParabolic.Capacity.Necessity.dyadicTime (base+k)) ⊆
        PParabolic.Analysis.Comparison.continuationCylinder R b := by
  intro k z hz
  have hz' := hwindow k ⟨subset_closure hz.1, hz.2⟩
  exact ⟨hz'.1, hz'.2.1⟩


/-- The continuous representatives of the same penalized evolution agree
on the whole continuation cylinder. -/
private theorem continuation_penalty_representatives_unique {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    (R b a : ℝ) (ha : 0 ≤ a) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : Continuous ψ) (hψb : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a) (j : ℕ)
    (P Q : PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b)
    (u v : PParabolic.Space n × ℝ → ℝ)
    (hP : ∀ T (hT : b < T), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
      (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) hp hT 0
      (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty j ψ) (P T hT))
    (hQ : ∀ T (hT : b < T), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
      (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) hp hT 0
      (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty j ψ) (Q T hT))
    (hu : ContinuousOn u (PParabolic.Analysis.Comparison.continuationCylinder R b))
    (hv : ContinuousOn v (PParabolic.Analysis.Comparison.continuationCylinder R b))
    (hurep : ∀ T (hT : b < T), ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] (P T hT).interior t)
    (hvrep : ∀ T (hT : b < T), ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => v (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] (Q T hT).interior t) :
    EqOn u v (PParabolic.Analysis.Comparison.continuationCylinder R b) := by
  intro z hz
  let T := max b z.2 + 1
  have hT : b < T := by dsimp [T]; linarith [le_max_left b z.2]
  have hzT : z.2 < T := by dsimp [T]; linarith [le_max_right b z.2]
  have hsub : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T ⊆
      PParabolic.Analysis.Comparison.continuationCylinder R b := by
    intro w hw
    exact ⟨hw.1, hw.2.1⟩
  have he := PParabolic.Obstacle.Internal.Necessity.continuous_penalty_representatives_unique hn p hp (PParabolic.euclideanBall R)
    (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) b T a hT ha ψ hψ hψb j
    (P T hT) (Q T hT) u v (hP T hT) (hQ T hT)
    (hu.mono hsub) (hv.mono hsub) (hurep T hT) (hvrep T hT)
  exact he ⟨hz.1, hz.2, hzT⟩


/-- The intrinsic compact carrier from a source neighborhood has the
reference margins and capacity bound required by the local-budget theorem. -/
private theorem singular_inner_carrier_reference {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpc : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val < 2)
    (T : PParabolic.IntrinsicData n p) (a : ℝ) (ha : 0 < a)
    (N i : ℕ) (q ρ R b c : ℝ) (hq : 0 < q)
    (hρ : ρ = PParabolic.intrinsicRadius p (N+i) q hq)
    (O : Set (PParabolic.Space n × ℝ)) (hO : IsCompact O)
    (hOQ : O ⊆ PParabolic.Capacity.cylinder
      (PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha (N+i) q hq))
    (hcap : ((PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p
      (Or.inl ⟨hpc,hp2⟩) { PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha (N+i) q hq with
        compactSet := O, isCompact := hO, subset := hOQ }) (Subtype.val ⁻¹' O)).toReal ≤
          2*T.threshold*q*ρ^n)
    (hb : b < -10*PParabolic.Capacity.Necessity.dyadicTime (N:ℤ)) (hc : 0 < c)
    (hwindow : closure (PParabolic.euclideanBall (n := n) (64*ρ)) ×ˢ
      Ioo (-5*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)) (PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)) ⊆
        PParabolic.euclideanBall R ×ˢ Ioo b c) :
    ∃ D : PParabolic.CapacityDatum n,
      D.compactSet = O ∧ D.height = a ∧
      closure (PParabolic.euclideanBall (n := n) D.radius) ⊆ PParabolic.euclideanBall R ∧
      b < D.bottom ∧ D.top < c+1 ∧
      (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inl ⟨hpc,hp2⟩) D).toReal ≤
        2*T.threshold*(q*ρ^n) := by
  let D : PParabolic.CapacityDatum n :=
    { PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha (N+i) q hq with
      compactSet := O, isCompact := hO, subset := hOQ }
  have ht0 (j : ℕ) : PParabolic.intrinsicTime j = PParabolic.Capacity.Necessity.dyadicTime (j:ℤ) := by
    simp [PParabolic.intrinsicTime, PParabolic.Capacity.Necessity.dyadicTime]
  have ht := ht0 (N+i)
  have hs : 0 < PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ) := PParabolic.Capacity.Internal.Necessity.dyadicTime_pos _
  have hsmall : PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ) ≤ PParabolic.Capacity.Necessity.dyadicTime (N:ℤ) := by
    dsimp [PParabolic.Capacity.Necessity.dyadicTime]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact_mod_cast (show -((N+i:ℕ):ℤ) ≤ -(N:ℤ) by omega)
  have hone : PParabolic.intrinsicTime (N+i) ≤ 1 := by
    dsimp [PParabolic.intrinsicTime]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  refine ⟨D, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · change closure (PParabolic.euclideanBall (n := n) (8*T.scale*
      PParabolic.intrinsicRadius p (N+i) q hq)) ⊆ PParabolic.euclideanBall R
    rw [T.singular_scale hp2, ← hρ]
    have heq : 8 * (8:ℝ) * ρ = 64*ρ := by ring
    rw [heq]
    intro x hx
    have hz : (x, (0:ℝ)) ∈ closure (PParabolic.euclideanBall (n := n) (64*ρ)) ×ˢ
      Ioo (-5*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)) (PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)) :=
      ⟨hx, by constructor <;> linarith⟩
    exact (hwindow hz).1
  · change b < -5 * PParabolic.intrinsicTime (N+i)
    rw [ht]
    have hsN := PParabolic.Capacity.Internal.Necessity.dyadicTime_pos (N:ℤ)
    linarith
  · change PParabolic.intrinsicTime (N+i) < c+1
    linarith
  · change ((PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p
      (Or.inl ⟨hpc,hp2⟩) D) (Subtype.val ⁻¹' O)).toReal ≤ _
    nlinarith [hcap]


/-- Choose the intrinsic compact carriers for all members of one finite family. -/
private theorem singular_finite_inner_carriers {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpc : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val < 2)
    (T : PParabolic.IntrinsicData n p) (a : ℝ) (ha : 0 < a)
    (N M : ℕ) (q ρ : ℕ → ℝ) (R b c : ℝ) (O : ℕ → Set (PParabolic.Space n × ℝ))
    (hfamily : ∀ i, i ≤ M → ∃ hq : 0 < q i,
      ρ i = PParabolic.intrinsicRadius p (N+i) (q i) hq ∧
      ∃ (hO : IsCompact (O i)) (hOQ : O i ⊆ PParabolic.Capacity.cylinder
        (PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha (N+i) (q i) hq)),
      ((PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p
        (Or.inl ⟨hpc,hp2⟩) { PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha (N+i) (q i) hq with
          compactSet := O i, isCompact := hO, subset := hOQ }) (Subtype.val ⁻¹' O i)).toReal ≤
            2*T.threshold*q i*(ρ i)^n)
    (hb : b < -10*PParabolic.Capacity.Necessity.dyadicTime (N:ℤ)) (hc : 0 < c)
    (hwindow : ∀ i, i ≤ M → closure (PParabolic.euclideanBall (n := n) (64*ρ i)) ×ˢ
      Ioo (-5*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)) (PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)) ⊆
        PParabolic.euclideanBall R ×ˢ Ioo b c) :
    ∃ D : ℕ → PParabolic.CapacityDatum n, ∀ i, i ≤ M →
      (D i).compactSet = O i ∧ (D i).height = a ∧
      closure (PParabolic.euclideanBall (n := n) (D i).radius) ⊆ PParabolic.euclideanBall R ∧
      b < (D i).bottom ∧ (D i).top < c+1 ∧
      (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inl ⟨hpc,hp2⟩) (D i)).toReal ≤
        2*T.threshold*(q i*(ρ i)^n) := by
  classical
  have hex : ∀ i, i ≤ M → ∃ D : PParabolic.CapacityDatum n,
      D.compactSet = O i ∧ D.height = a ∧
      closure (PParabolic.euclideanBall (n := n) D.radius) ⊆ PParabolic.euclideanBall R ∧
      b < D.bottom ∧ D.top < c+1 ∧
      (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inl ⟨hpc,hp2⟩) D).toReal ≤
        2*T.threshold*(q i*(ρ i)^n) := by
    intro i hi
    obtain ⟨hq, hρ, hO, hOQ, hcap⟩ := hfamily i hi
    exact singular_inner_carrier_reference hn p hpc hp2 T a ha N i (q i) (ρ i)
      R b c hq hρ (O i) hO hOQ hcap hb hc (hwindow i hi)
  let D0 := Classical.choose (hex 0 (Nat.zero_le M))
  let D : ℕ → PParabolic.CapacityDatum n := fun i =>
    if hi : i ≤ M then Classical.choose (hex i hi) else D0
  refine ⟨D, ?_⟩
  intro i hi
  simpa [D, hi] using Classical.choose_spec (hex i hi)


/-- Equality of the representatives identifies the restricted source integrals. -/
private theorem penalty_source_integral_congr {n : ℕ} (R b : ℝ)
    (ψ u v f : PParabolic.Space n × ℝ → ℝ) (ν : ℝ) (S : Set (PParabolic.Space n × ℝ))
    (hS : MeasurableSet S) (hSQ : S ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b)
    (huv : EqOn u v (PParabolic.Analysis.Comparison.continuationCylinder R b))
    (hf : ∀ z ∈ S, f z = ν * max (ψ z - u z) 0) :
    (∫ z in S, f z ∂(MeasureTheory.volume.prod MeasureTheory.volume)) =
      ∫ z in S, ν * max (ψ z - v z) 0 ∂(MeasureTheory.volume.prod MeasureTheory.volume) := by
  apply MeasureTheory.setIntegral_congr_fun hS
  intro z hz
  rw [hf z hz, huv (hSQ hz)]


/-- Local budget for a fixed finite source family, uniformly over references. -/
private theorem singular_fixed_family_local_budget {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpc : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val < 2)
    :
    let hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val := Or.inl ⟨hpc,hp2⟩
    let recp := PParabolic.exists_capacitaryReception n hn p hp
    let Lrec := Classical.choose recp
    let Cstar := Classical.choose (Classical.choose_spec recp)
    ∃ C0 : ℝ, 0 < C0 ∧
    ∀ (T : PParabolic.IntrinsicData n p), T.scale = Lrec → T.threshold = Cstar →
    ∀ (a : ℝ) (ha : 0 < a) (N M : ℕ) (K : ℝ), 0 < K →
    ∀ d : ℕ → ℝ, (∀ i, 0 ≤ d i) → Summable d → (∃ i, 0 < d i) →
    ∀ (O L : ℕ → Set (PParabolic.Space n × ℝ)) (ψ : ℕ → PParabolic.Space n × ℝ → ℝ),
    let base : ℤ := (N:ℤ)-1
    let q : ℕ → ℝ := fun i => PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i
    let ρ : ℕ → ℝ := fun i => PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K d i
    let r : ℕ → ℝ := fun i => PParabolic.Capacity.Necessity.intrinsicRadius p.val
      (PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d i) (base+i)
    (∀ i, i ≤ M → IsCompact (O i) ∧
      (∀ z ∈ O i, z.2 ∈ Icc (-9*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)/2)
        (-3*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)/2)) ∧
      (∀ z ∈ L i, 3*ρ i/4 < PParabolic.spatialLength z.1 ∧
        z.2 ∈ Icc (-9*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)/2) (-3*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)/2)) ∧
      ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
      tsupport (ψ i) ⊆ O i ∪ L i ∧ (∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ a) ∧
      ∃ hq : 0 < q i, ρ i = PParabolic.intrinsicRadius p (N+i) (q i) hq ∧
      ∃ (hO : IsCompact (O i)) (hOQ : O i ⊆ PParabolic.Capacity.cylinder
        (PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha (N+i) (q i) hq)),
        ((PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p (Or.inl ⟨hpc,hp2⟩)
          { PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha (N+i) (q i) hq with
            compactSet := O i, isCompact := hO, subset := hOQ }) (Subtype.val ⁻¹' O i)).toReal ≤
              2*T.threshold*q i*(ρ i)^n) →
    ∀ R b c : ℝ, 0 < R → b < c → 0 < c → b < -10*PParabolic.Capacity.Necessity.dyadicTime (N:ℤ) →
    (∀ i, i ≤ M → O i ∪ L i ⊆ PParabolic.euclideanBall R ×ˢ Ioo b c) →
    (∀ i, i ≤ M → closure (PParabolic.euclideanBall (n := n) (64*ρ i)) ×ˢ
      Ioo (-5*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)) (PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)) ⊆
        PParabolic.euclideanBall R ×ˢ Ioo b c) →
    (∀ k, closure (PParabolic.euclideanBall (n := n) (r k)) ×ˢ
      Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime (base+k)) (-2*PParabolic.Capacity.Necessity.dyadicTime (base+k)) ⊆
        PParabolic.euclideanBall R ×ˢ Ioo b c) →
    let I := Finset.range (M+1)
    let hI : I.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ M)⟩
    let ψmax := I.sup' hI ψ
    ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b,
    ∃ u : ℕ → PParabolic.Space n × ℝ → ℝ,
      (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p (Or.inl ⟨hpc,hp2⟩))
        hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψmax) (paths j S hS)) ∧
      (∀ j, ContinuousOn (u j) (PParabolic.Analysis.Comparison.continuationCylinder R b)) ∧
      (∀ j S (hS : b < S), ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S,
        (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] (paths j S hS).interior t) ∧
      (∀ j (P : PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b) (v : PParabolic.Space n × ℝ → ℝ),
        (∀ S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R) (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p (Or.inl ⟨hpc,hp2⟩))
          hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψmax) (P S hS)) →
        ContinuousOn v (PParabolic.Analysis.Comparison.continuationCylinder R b) →
        (∀ S (hS : b < S), ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S,
          (fun x => v (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] (P S hS).interior t) →
        EqOn (u j) v (PParabolic.Analysis.Comparison.continuationCylinder R b)) ∧
      ∀ j k, (∫ z in PParabolic.euclideanBall (r k) ×ˢ
        Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime (base+k)) (-2*PParabolic.Capacity.Necessity.dyadicTime (base+k)),
        ((j+1:ℕ):ℝ)*max (ψmax z-u j z) 0 ∂(volume.prod volume)) ≤
          C0 * PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d k * r k ^ n := by
  classical
  dsimp only
  let recp := PParabolic.exists_capacitaryReception n hn p (Or.inl ⟨hpc,hp2⟩)
  let Cstar := Classical.choose (Classical.choose_spec recp)
  have hCstar : 0 < Cstar := by
    obtain ⟨c0,η,hL,hC, _⟩ := Classical.choose_spec (Classical.choose_spec recp)
    exact hC
  obtain ⟨C0,hC0,hbudget⟩ := PParabolic.Boundary.Internal.Necessity.singular_local_budget_parent hn p hpc hp2 Cstar hCstar
  refine ⟨C0,hC0,?_⟩
  intro T _hscale hthreshold a ha N M K hK d hd hs hne O L ψ
  change T.threshold = Cstar at hthreshold
  intro hfamily R b c hR hbc hc hb hsets hcyl hiter
  let base : ℤ := (N:ℤ)-1
  let q : ℕ → ℝ := fun i => PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i
  let ρ : ℕ → ℝ := fun i => PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K d i
  let r : ℕ → ℝ := fun i => PParabolic.Capacity.Necessity.intrinsicRadius p.val
    (PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d i) (base+i)
  let I := Finset.range (M+1)
  let hI : I.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ M)⟩
  let O' : ℕ → Set (PParabolic.Space n × ℝ) := fun i => if i ≤ M then O i else ∅
  let L' : ℕ → Set (PParabolic.Space n × ℝ) := fun i => if i ≤ M then L i else ∅
  have hindex (i : ℕ) (hi : i ∈ I) : i ≤ M := by
    simpa [I, Finset.mem_range, Nat.lt_succ_iff] using hi
  have hgeom := finite_singular_neighborhoods_extend N M ρ O L
    (fun i hi => (hfamily i hi).1)
    (fun i hi => (hfamily i hi).2.1)
    (fun i hi => (hfamily i hi).2.2.1)
  have hcapfamily : ∀ i, i ≤ M → ∃ hq : 0 < q i,
      ρ i = PParabolic.intrinsicRadius p (N+i) (q i) hq ∧
      ∃ (hO : IsCompact (O i)) (hOQ : O i ⊆ PParabolic.Capacity.cylinder
        (PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha (N+i) (q i) hq)),
      ((PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p (Or.inl ⟨hpc,hp2⟩)
        { PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha (N+i) (q i) hq with
          compactSet := O i, isCompact := hO, subset := hOQ }) (Subtype.val ⁻¹' O i)).toReal ≤
            2*T.threshold*q i*(ρ i)^n := by
    intro i hi
    exact (hfamily i hi).2.2.2.2.2.2.2
  obtain ⟨D,hD⟩ := singular_finite_inner_carriers hn p hpc hp2 T a ha N M q ρ R b c O
    hcapfamily hb hc hcyl
  have hψ : ∀ i ∈ I, ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
      tsupport (ψ i) ⊆ O' i ∪ L' i ∧ ∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ a := by
    intro i hi
    have hi' := hindex i hi
    obtain ⟨_,_,_,hsm,hcompact,hsupp,hbound,_⟩ := hfamily i hi'
    exact ⟨hsm,hcompact,by simpa [O',L',hi'] using hsupp,hbound⟩
  have href : ∀ i ∈ I, O' i ∪ L' i ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c := by
    intro i hi
    simpa [O',L',hindex i hi,PParabolic.spaceTimeCylinder] using hsets i (hindex i hi)
  have hQ := singular_iteration_cylinders_in_continuation r base R b c hiter
  obtain ⟨paths,u,f,hsol,_huniq,hcont,hrep,hsource,_hempty,hbound⟩ :=
    hbudget base K hK d hd hs hne R b c a hR hbc ha I ψ O' L' hψ href
      hgeom.1 hgeom.2.1 hgeom.2.2.1 hgeom.2.2.2 hQ D
      (fun i hi => by simpa [O',hindex i hi] using (hD i (hindex i hi)).1)
      (fun i hi => (hD i (hindex i hi)).2.1)
      (fun i hi => (hD i (hindex i hi)).2.2.1)
      (fun i hi => (hD i (hindex i hi)).2.2.2.1)
      (fun i hi => (hD i (hindex i hi)).2.2.2.2.1)
      (fun i hi => by simpa only [← hthreshold] using (hD i (hindex i hi)).2.2.2.2.2)
  simp only [dif_pos hI] at hsol hsource
  obtain ⟨hψcont,_hcψ,_hsψ,hψbounds,_hrest⟩ :=
    PParabolic.Capacity.Internal.Necessity.necessity_finite_max_potentials_use_source hn p (Or.inl ⟨hpc,hp2⟩)
      R hR b c a hbc ha.le I hI ψ O' L' hψ href
  refine ⟨paths,u,hsol,hcont,hrep,?_,?_⟩
  · intro j P v hP hv hvrep
    exact continuation_penalty_representatives_unique hn p
      (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p (Or.inl ⟨hpc,hp2⟩))
      R b a ha.le (I.sup' hI ψ) hψcont hψbounds (j+1)
      (paths j) P (u j) v (hsol j) hP (hcont j) hv (hrep j) hvrep
  intro j k
  have hmeas : MeasurableSet (PParabolic.euclideanBall (n := n) (r k) ×ˢ
      Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime (base+k)) (-2*PParabolic.Capacity.Necessity.dyadicTime (base+k))) :=
    (PParabolic.Analysis.isOpen_euclideanBall (r k)).measurableSet.prod measurableSet_Ioo
  have heq := MeasureTheory.setIntegral_congr_fun
    (μ := (volume : Measure (PParabolic.Space n)).prod volume) hmeas (hsource j k)
  rw [← heq]
  exact hbound j k

/-- Apply the local budget to every prefix of the same source construction. -/
private theorem finite_fixed_family_budget_with_window {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpc : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val < 2) :
    let hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val := Or.inl ⟨hpc,hp2⟩
    let recp := PParabolic.exists_capacitaryReception n hn p hp
    let Lrec := Classical.choose recp
    let Cstar := Classical.choose (Classical.choose_spec recp)
    let K := 2 / (PParabolic.Capacity.Necessity.regularizationAlpha p.val * PParabolic.Capacity.Necessity.regularizationGamma p.val)
    ∃ C0 : ℝ, 0 < C0 ∧ ∀ (T : PParabolic.IntrinsicData n p), T.scale = Lrec → T.threshold = Cstar →
    ∀ (a R0 : ℝ) (ha : 0 < a) (N M : ℕ)
      (d : ℕ → ℝ) (O L : ℕ → Set (PParabolic.Space n × ℝ))
      (Rψ : ℝ) (ψ : ℕ → PParabolic.Space n × ℝ → ℝ),
    (∀ i, 0 ≤ d i) → Summable d → (∃ i, 0 < d i) →
    (∀ i, i ≤ M →
      let j := N+i
      let ρ := PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius ((N:ℤ)-1) p.val K d i
      let E := T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
        Icc (-4*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)))
      IsCompact (O i) ∧ IsCompact (L i) ∧
      PParabolic.Capacity.Internal.Necessity.innerCore E ρ ⊆ interior (O i) ∧ PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ ⊆ interior (L i) ∧
      E ⊆ interior (O i) ∪ interior (L i) ∧
      L i ⊆ {z | 3*ρ/4 < PParabolic.spatialLength z.1 ∧
        z.2 ∈ Icc (-9*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)/2) (-3*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)/2)} ∧
      (PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ = ∅ → L i = ∅) ∧
      O i ⊆ PParabolic.euclideanBall (2*ρ) ×ˢ Ioo (-9*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)/2) (-3*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)/2) ∧
      ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
      (∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ a) ∧
      (∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧ E ⊆ V ∧ ∀ z ∈ V, ψ i z = a) ∧
      tsupport (ψ i) ⊆ O i ∪ L i ∧
      tsupport (ψ i) ⊆ PParabolic.euclideanBall Rψ ×ˢ (univ : Set ℝ) ∧
      let q := PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ ((N:ℤ)-1) p.val K d i
      ∃ (hq : 0 < q) (hOc : IsCompact (O i))
        (hOQ : O i ⊆ PParabolic.Capacity.cylinder (PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j q hq)),
        let dO : PParabolic.CapacityDatum n := { PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j q hq with
          compactSet := O i, isCompact := hOc, subset := hOQ }
        (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp dO) (Subtype.val ⁻¹' O i) < ⊤ ∧
        ((PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp dO) (Subtype.val ⁻¹' O i)).toReal ≤
          2*T.threshold*q*ρ^n) →
    let base : ℤ := (N:ℤ)-1
    let ρ : ℕ → ℝ := fun i => PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K d i
    let r : ℕ → ℝ := fun i => PParabolic.Capacity.Necessity.intrinsicRadius p.val
      (PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d i) (base+i)
    ∀ Rmin bmax c : ℝ, 0 < Rmin → bmax < 0 → 0 < c →
    bmax < -10*PParabolic.Capacity.Necessity.dyadicTime (N:ℤ) →
    (∀ i, i ≤ M → ∃ hq : 0 < PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i,
      ρ i = PParabolic.intrinsicRadius p (N+i)
        (PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i) hq) →
    (∀ Rref b : ℝ, Rmin ≤ Rref → b ≤ bmax →
      b < -10*PParabolic.Capacity.Necessity.dyadicTime (N:ℤ) ∧ b < c ∧
      T.theta ⊆ PParabolic.euclideanBall Rref ×ˢ Ioi b ∧
      (∀ i, i ≤ M → O i ∪ L i ⊆ PParabolic.euclideanBall Rref ×ˢ Ioo b c) ∧
      (∀ i, i ≤ M → tsupport (ψ i) ⊆ PParabolic.euclideanBall Rref ×ˢ Ioo b c) ∧
      (∀ i, i ≤ M → closure (PParabolic.euclideanBall (n := n) (64*ρ i)) ×ˢ
        Ioo (-5*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)) (PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)) ⊆
          PParabolic.euclideanBall Rref ×ˢ Ioo b c) ∧
      (∀ k : ℕ, closure (PParabolic.euclideanBall (n := n) (r k)) ×ˢ
        Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime (base+k)) (-2*PParabolic.Capacity.Necessity.dyadicTime (base+k)) ⊆
          PParabolic.euclideanBall Rref ×ˢ Ioo b c)) →
    ∀ (m : ℕ), m ≤ M → ∀ Rref b : ℝ, Rmin ≤ Rref → b ≤ bmax →
    let I := Finset.range (m+1)
    let hI : I.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
    let ψmax := I.sup' hI ψ
    ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n Rref b,
    ∃ u : ℕ → PParabolic.Space n × ℝ → ℝ,
      (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall Rref)
        (PParabolic.Analysis.isBounded_euclideanBall Rref) (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hp)
        hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψmax) (paths j S hS)) ∧
      (∀ j, ContinuousOn (u j) (PParabolic.Analysis.Comparison.continuationCylinder Rref b)) ∧
      (∀ j S (hS : b < S), ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S,
        (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall Rref)]
          (paths j S hS).interior t) ∧
      (∀ j (P : PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n Rref b) (v : PParabolic.Space n × ℝ → ℝ),
        (∀ S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall Rref)
          (PParabolic.Analysis.isBounded_euclideanBall Rref) (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hp)
          hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψmax) (P S hS)) →
        ContinuousOn v (PParabolic.Analysis.Comparison.continuationCylinder Rref b) →
        (∀ S (hS : b < S), ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S,
          (fun x => v (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall Rref)] (P S hS).interior t) →
        EqOn (u j) v (PParabolic.Analysis.Comparison.continuationCylinder Rref b)) ∧
      ∀ j k, (∫ z in PParabolic.euclideanBall (r k) ×ˢ
        Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime (base+k)) (-2*PParabolic.Capacity.Necessity.dyadicTime (base+k)),
        ((j+1:ℕ):ℝ)*max (ψmax z-u j z) 0 ∂(volume.prod volume)) ≤
          C0 * PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d k * r k ^ n := by
  classical
  dsimp only
  obtain ⟨C0,hC0,hbud⟩ := singular_fixed_family_local_budget hn p hpc hp2
  refine ⟨C0,hC0,?_⟩
  intro T hL hC a R0 ha N M d O L Rψ ψ hd hs hne hfamily Rmin bmax c hRm _hbm hc _hbm10 hradius href m hm Rref b
    hRref hb
  obtain ⟨hb10,hbc,_hΘ,hsets,_hsupp,hcyl,hiter⟩ := href Rref b hRref hb
  let K : ℝ := 2/(PParabolic.Capacity.Necessity.regularizationAlpha p.val*PParabolic.Capacity.Necessity.regularizationGamma p.val)
  have hK : 0 < K := by dsimp [K,PParabolic.Capacity.Necessity.regularizationAlpha,PParabolic.Capacity.Necessity.regularizationGamma]; positivity
  have hfamily' : ∀ i, i ≤ m →
      IsCompact (O i) ∧
      (∀ z ∈ O i, z.2 ∈ Icc (-9*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)/2)
        (-3*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)/2)) ∧
      (∀ z ∈ L i, 3*PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius ((N:ℤ)-1) p.val K d i/4 < PParabolic.spatialLength z.1 ∧
        z.2 ∈ Icc (-9*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)/2) (-3*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)/2)) ∧
      ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
      tsupport (ψ i) ⊆ O i ∪ L i ∧ (∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ a) ∧
      ∃ hq : 0 < PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ ((N:ℤ)-1) p.val K d i,
        PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius ((N:ℤ)-1) p.val K d i =
          PParabolic.intrinsicRadius p (N+i) (PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ ((N:ℤ)-1) p.val K d i) hq ∧
      ∃ (hO : IsCompact (O i)) (hOQ : O i ⊆ PParabolic.Capacity.cylinder
        (PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha (N+i) (PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ ((N:ℤ)-1) p.val K d i) hq)),
      ((PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p (Or.inl ⟨hpc,hp2⟩)
        { PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha (N+i) (PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ ((N:ℤ)-1) p.val K d i) hq with
          compactSet := O i, isCompact := hO, subset := hOQ }) (Subtype.val ⁻¹' O i)).toReal ≤
        2*T.threshold*PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ ((N:ℤ)-1) p.val K d i *
          (PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius ((N:ℤ)-1) p.val K d i)^n := by
    intro i hi
    have hiM := hi.trans hm
    obtain ⟨hO,_hLc,_hci,_hfo,_hcover,hband,_hempty,hgeom,hsm,hcompact,
      hbound,_hnear,hsupport,_hspatial,hcap⟩ := hfamily i hiM
    obtain ⟨hq,hOc,hOQ,_hfinite,hcap⟩ := hcap
    obtain ⟨_hq',hr⟩ := hradius i hiM
    refine ⟨hO,?_,hband,hsm,hcompact,hsupport,hbound,hq,?_,hOc,hOQ,hcap⟩
    · intro z hz
      exact ⟨(hgeom hz).2.1.le,(hgeom hz).2.2.le⟩
    · exact hr
  exact hbud T hL hC a ha N m K hK d hd hs hne O L ψ hfamily'
    Rref b c (lt_of_lt_of_le hRm hRref) hbc hc hb10
    (fun i hi => hsets i (hi.trans hm)) (fun i hi => hcyl i (hi.trans hm)) hiter

theorem _root_.PParabolic.Boundary.Internal.Necessity.potential_singular_fixed_family_budget {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpc : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val < 2) :
    let hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val := Or.inl ⟨hpc,hp2⟩
    let recp := PParabolic.exists_capacitaryReception n hn p hp
    let Lrec := Classical.choose recp
    let Cstar := Classical.choose (Classical.choose_spec recp)
    let K := 2 / (PParabolic.Capacity.Necessity.regularizationAlpha p.val * PParabolic.Capacity.Necessity.regularizationGamma p.val)
    ∃ C0 : ℝ, 0 < C0 ∧ ∀ (T : PParabolic.IntrinsicData n p), T.scale = Lrec → T.threshold = Cstar →
    ∀ (a R0 : ℝ) (ha : 0 < a) (N M : ℕ)
      (d : ℕ → ℝ) (O L : ℕ → Set (PParabolic.Space n × ℝ))
      (Rψ : ℝ) (ψ : ℕ → PParabolic.Space n × ℝ → ℝ),
    (∀ i, 0 ≤ d i) → Summable d → (∃ i, 0 < d i) →
    (∀ i, i ≤ M →
      let j := N+i
      let ρ := PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius ((N:ℤ)-1) p.val K d i
      let E := T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
        Icc (-4*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)))
      IsCompact (O i) ∧ IsCompact (L i) ∧
      PParabolic.Capacity.Internal.Necessity.innerCore E ρ ⊆ interior (O i) ∧ PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ ⊆ interior (L i) ∧
      E ⊆ interior (O i) ∪ interior (L i) ∧
      L i ⊆ {z | 3*ρ/4 < PParabolic.spatialLength z.1 ∧
        z.2 ∈ Icc (-9*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)/2) (-3*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)/2)} ∧
      (PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ = ∅ → L i = ∅) ∧
      O i ⊆ PParabolic.euclideanBall (2*ρ) ×ˢ Ioo (-9*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)/2) (-3*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)/2) ∧
      ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
      (∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ a) ∧
      (∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧ E ⊆ V ∧ ∀ z ∈ V, ψ i z = a) ∧
      tsupport (ψ i) ⊆ O i ∪ L i ∧
      tsupport (ψ i) ⊆ PParabolic.euclideanBall Rψ ×ˢ (univ : Set ℝ) ∧
      let q := PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ ((N:ℤ)-1) p.val K d i
      ∃ (hq : 0 < q) (hOc : IsCompact (O i))
        (hOQ : O i ⊆ PParabolic.Capacity.cylinder (PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j q hq)),
        let dO : PParabolic.CapacityDatum n := { PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j q hq with
          compactSet := O i, isCompact := hOc, subset := hOQ }
        (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp dO) (Subtype.val ⁻¹' O i) < ⊤ ∧
        ((PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp dO) (Subtype.val ⁻¹' O i)).toReal ≤
          2*T.threshold*q*ρ^n) →
    let base : ℤ := (N:ℤ)-1
    let ρ : ℕ → ℝ := fun i => PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K d i
    let r : ℕ → ℝ := fun i => PParabolic.Capacity.Necessity.intrinsicRadius p.val
      (PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d i) (base+i)
    ∃ Rmin bmax c : ℝ, 0 < Rmin ∧ bmax < 0 ∧ 0 < c ∧
    bmax < -10*PParabolic.Capacity.Necessity.dyadicTime (N:ℤ) ∧
    (∀ i, i ≤ M → ∃ hq : 0 < PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i,
      ρ i = PParabolic.intrinsicRadius p (N+i)
        (PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i) hq) ∧
    (∀ Rref b : ℝ, Rmin ≤ Rref → b ≤ bmax →
      b < -10*PParabolic.Capacity.Necessity.dyadicTime (N:ℤ) ∧ b < c ∧
      T.theta ⊆ PParabolic.euclideanBall Rref ×ˢ Ioi b ∧
      (∀ i, i ≤ M → O i ∪ L i ⊆ PParabolic.euclideanBall Rref ×ˢ Ioo b c) ∧
      (∀ i, i ≤ M → tsupport (ψ i) ⊆ PParabolic.euclideanBall Rref ×ˢ Ioo b c) ∧
      (∀ i, i ≤ M → closure (PParabolic.euclideanBall (n := n) (64*ρ i)) ×ˢ
        Ioo (-5*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)) (PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)) ⊆
          PParabolic.euclideanBall Rref ×ˢ Ioo b c) ∧
      (∀ k : ℕ, closure (PParabolic.euclideanBall (n := n) (r k)) ×ˢ
        Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime (base+k)) (-2*PParabolic.Capacity.Necessity.dyadicTime (base+k)) ⊆
          PParabolic.euclideanBall Rref ×ˢ Ioo b c)) ∧
    ∀ (m : ℕ), m ≤ M → ∀ Rref b : ℝ, Rmin ≤ Rref → b ≤ bmax →
    let I := Finset.range (m+1)
    let hI : I.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
    let ψmax := I.sup' hI ψ
    ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n Rref b,
    ∃ u : ℕ → PParabolic.Space n × ℝ → ℝ,
      (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall Rref)
        (PParabolic.Analysis.isBounded_euclideanBall Rref) (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hp)
        hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψmax) (paths j S hS)) ∧
      (∀ j, ContinuousOn (u j) (PParabolic.Analysis.Comparison.continuationCylinder Rref b)) ∧
      (∀ j S (hS : b < S), ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S,
        (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall Rref)]
          (paths j S hS).interior t) ∧
      (∀ j (P : PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n Rref b) (v : PParabolic.Space n × ℝ → ℝ),
        (∀ S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall Rref)
          (PParabolic.Analysis.isBounded_euclideanBall Rref) (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hp)
          hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψmax) (P S hS)) →
        ContinuousOn v (PParabolic.Analysis.Comparison.continuationCylinder Rref b) →
        (∀ S (hS : b < S), ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S,
          (fun x => v (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall Rref)] (P S hS).interior t) →
        EqOn (u j) v (PParabolic.Analysis.Comparison.continuationCylinder Rref b)) ∧
      ∀ j k, (∫ z in PParabolic.euclideanBall (r k) ×ˢ
        Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime (base+k)) (-2*PParabolic.Capacity.Necessity.dyadicTime (base+k)),
        ((j+1:ℕ):ℝ)*max (ψmax z-u j z) 0 ∂(volume.prod volume)) ≤
          C0 * PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d k * r k ^ n := by
  classical
  dsimp only
  obtain ⟨C0,hC0,hbudget⟩ := Wiener.Necessity.finite_fixed_family_budget_with_window hn p hpc hp2
  refine ⟨C0,hC0,?_⟩
  intro T hL hC a R0 ha N M d O L Rψ ψ hd hs hne hfamily
  have hO : ∀ i, i ≤ (N+M)-N → IsCompact (O i) := by
    intro i hi
    exact (hfamily i (by omega)).1
  have hL' : ∀ i, i ≤ (N+M)-N → IsCompact (L i) := by
    intro i hi
    exact (hfamily i (by omega)).2.1
  have htime : ∀ i, i ≤ (N+M)-N → ∀ z ∈ O i ∪ L i,
      z.2 ∈ Icc (-9*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)/2) (-3*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)/2) := by
    intro i hi z hz
    obtain ⟨_hO,_hLc,_hci,_hfo,_hcover,hband,_hempty,hgeom,_hrest⟩ := hfamily i (by omega)
    rcases hz with hzO | hzL
    · exact ⟨(hgeom hzO).2.1.le,(hgeom hzO).2.2.le⟩
    · exact (hband hzL).2
  have hsupp : ∀ i, i ≤ (N+M)-N → tsupport (ψ i) ⊆ O i ∪ L i := by
    intro i hi
    obtain ⟨_hO,_hLc,_hci,_hfo,_hcover,_hband,_hempty,_hgeom,_hsm,_hcompact,
      _hbound,_hnear,hsupport,_hspatial,_hcap⟩ := hfamily i (by omega)
    exact hsupport
  have hq : ∀ i, i ≤ (N+M)-N → 0 < PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ ((N:ℤ)-1) p.val
      (2/(PParabolic.Capacity.Necessity.regularizationAlpha p.val*PParabolic.Capacity.Necessity.regularizationGamma p.val)) d i := by
    intro i hi
    obtain ⟨_hO,_hLc,_hci,_hfo,_hcover,_hband,_hempty,_hgeom,_hsm,_hcompact,
      _hbound,_hnear,_hsupport,_hspatial,hcap⟩ := hfamily i (by omega)
    exact hcap.choose
  obtain ⟨Rmin,bmax,c,hRm,hbm,hc,hbm10,hradius,href⟩ :=
    PParabolic.Boundary.Internal.Necessity.potential_singular_reference_thresholds_for_family hn p hpc hp2 T hL hC N (N+M)
      d O L ψ hd hs hne hO hL' htime hsupp hq
  have hidx : N+M-N = M := by omega
  rw [hidx] at hradius href
  refine ⟨Rmin,bmax,c,hRm,hbm,hc,hbm10,hradius,href,?_⟩
  exact hbudget T hL hC a R0 ha N M d O L Rψ ψ hd hs hne hfamily
    Rmin bmax c hRm hbm hc hbm10 hradius href

end Wiener.Necessity
end
