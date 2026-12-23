/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.PerronIdentifiedLimitData
public import PParabolic.Boundary.Necessity.IntrinsicNecessityComplementContact
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set Filter Wiener Wiener.Comparison Wiener.PotentialTheory
open MeasureTheory Wiener.Capacity Wiener.Sufficiency Wiener.LocalEnergy.Weak Wiener.LocalEnergy.Degenerate Wiener.Evolution Wiener.Evolution.Penalty Wiener.Replacement Wiener.LocalEnergy.Weak.Trace Wiener.LocalEnergy.Singular.Comparison
open scoped Topology BigOperators ENNReal

theorem _root_.PParabolic.Boundary.Internal.Necessity.perron_on_source_window {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (Θ Q : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ) (hΘbdd : Bornology.IsBounded Θ)
    (hzero : ((0:PParabolic.Space n),(0:ℝ)) ∈ frontier Θ)
    (U : PParabolic.Space n × ℝ → EReal) (hU : PParabolic.IsSuperparabolic p Q U)
    (hsub : PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ ⊆ Q)
    (hUnonneg : ∀ z ∈ PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ, (0:EReal) ≤ U z)
    (hUbdd : ∃ M : ℝ, ∀ z ∈ PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ, U z ≤ (M:EReal))
    (h R s : ℝ) (hh : 0 < h) (hR : 0 < R) (hs : 0 < s)
    (hcontact : ∀ ξ, ξ ∉ Θ → PParabolic.spatialLength ξ.1 ≤ R → -2*s < ξ.2 → ξ.2 < 0 →
      ξ ∈ Q ∧ U ξ = (h:EReal))
    (z : ℕ → PParabolic.Space n × ℝ) (hz : ∀ j, z j ∈ PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ)
    (hzlim : Tendsto z atTop (𝓝 ((0:PParabolic.Space n),(0:ℝ))))
    (hsmall : ∀ j, U (z j) < ((h/2:ℝ):EReal)) :
    Filter.limsup (fun j => U (z j)) atTop ≤ ((h/2:ℝ):EReal) ∧
    ¬ PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p Θ ⟨((0:PParabolic.Space n),(0:ℝ)),hzero⟩ := by
  let W : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall (R/2) ×ˢ Ioo (-2*s) (2*s)
  have hW : IsOpen W := (PParabolic.Analysis.isOpen_euclideanBall (R/2)).prod isOpen_Ioo
  have hzeroW : ((0:PParabolic.Space n),(0:ℝ)) ∈ W := by
    constructor
    · change PParabolic.spatialLength (0 : PParabolic.Space n) < R/2
      simpa [PParabolic.Analysis.spatialLength_eq_norm] using (show (0:ℝ) < R/2 by linarith)
    · change -2*s < (0:ℝ) ∧ (0:ℝ) < 2*s
      constructor <;> linarith
  have hbd : ∀ ξ ∈ frontier Θ, ξ ∈ W → ξ.2 < 0 → ξ ∈ Q ∧ U ξ = (h:EReal) := by
    intro ξ hξ hξW hξt
    have hnot : ξ ∉ Θ := by
      intro hmem
      rw [frontier, hΘ.interior_eq] at hξ
      exact hξ.2 hmem
    have hsp : PParabolic.spatialLength ξ.1 ≤ R := by
      have hhR : PParabolic.spatialLength ξ.1 < R/2 := hξW.1
      linarith
    exact hcontact ξ hnot hsp hξW.2.1 hξt
  exact PParabolic.Boundary.Internal.Necessity.perron_from_identified_limit_data hn p hp Θ Q hΘ hΘbdd hzero U hU hsub hUnonneg hUbdd h hh W hW hzeroW hbd z hz hzlim hsmall

private theorem source_window_boundary {n : ℕ} {p : PParabolic.Exponent}
    (Θ Q : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ)
    (U : PParabolic.Space n × ℝ → EReal) (hU : PParabolic.IsSuperparabolic p Q U)
    (hsub : PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ ⊆ Q) (h R s : ℝ) (hR : 0 < R)
    (hcontact : ∀ ξ, ξ ∉ Θ → PParabolic.spatialLength ξ.1 ≤ R → -2*s < ξ.2 → ξ.2 < 0 →
      ξ ∈ Q ∧ U ξ = (h:EReal)) :
    ∀ ξ ∈ frontier Θ, ξ ∈ PParabolic.euclideanBall (R/2) ×ˢ Ioo (-2*s) (2*s) → ξ.2 < 0 →
      (h:EReal) ≤ Filter.liminf U (𝓝[PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ] ξ) := by
  intro ξ hξ hξW hξt
  have hnot : ξ ∉ Θ := by
    intro hmem
    rw [frontier, hΘ.interior_eq] at hξ
    exact hξ.2 hmem
  have hsp : PParabolic.spatialLength ξ.1 ≤ R := by
    have hlt : PParabolic.spatialLength ξ.1 < R/2 := hξW.1
    linarith
  obtain ⟨hξQ,heq⟩ := hcontact ξ hnot hsp hξW.2.1 hξt
  have hlsc := (hU.1 ξ hξQ).mono hsub
  simpa only [heq] using lowerSemicontinuousWithinAt_iff_le_liminf.mp hlsc

theorem _root_.PParabolic.Boundary.Internal.Necessity.necessity_regular_perron_source {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) :
    let hW := PParabolic.Boundary.Necessity.remainder_waiting_to_staged_statement hn p
    let L := PParabolic.Boundary.Necessity.upperMainGrowthScale hn p hW
    let Cstar := PParabolic.Boundary.Necessity.upperMainGrowthThreshold hn p hW
    let B := PParabolic.Boundary.Internal.Necessity.upperMainSourceGrowthCoefficient hn p hW
    ∃ (A : ℝ) (hA : 1 < A) (C : ℝ) (_hC : 0 < C),
    ∀ (T : PParabolic.IntrinsicData n p.val), T.scale = L → T.threshold = Cstar →
    ∀ (a R₀ : ℝ) (ha : 0 < a), 0 < R₀ →
    Summable (fun j => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j) →
    ∃ (N : ℕ) (_hN : 1 ≤ N) (q : ℕ → ℝ) (hq : ∀ j, 0 < q j),
    let h := a/A
    let r : ℕ → ℝ := fun j => PParabolic.intrinsicRadius p.val j (q j) (hq j)
    let E : ℕ → Set (PParabolic.Space n × ℝ) := fun j => T.thetaᶜ ∩
      (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j))
    let F := fun j => PParabolic.Capacity.Internal.Necessity.outerRemainder (E j) (r j)
    let K := fun j => PParabolic.Capacity.Internal.Necessity.innerCore (E j) (r j)
    let d := fun j => PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j (q j) (hq j)
    let Site := fun (G O : ℕ → Set (PParabolic.Space n × ℝ)) (ψ θ : ℕ → PParabolic.Space n × ℝ → ℝ)
      (hG : ∀ j, IsCompact (G j)) (hO : ∀ j, IsCompact (O j)) (j : ℕ) =>
    ((F j ⊆ interior (G j) ∧ K j ⊆ interior (O j) ∧
       G j ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-9*PParabolic.intrinsicTime j/2) (-3*PParabolic.intrinsicTime j/2) ∧
       O j ⊆ PParabolic.euclideanBall (2*r j) ×ˢ Icc (-9*PParabolic.intrinsicTime j/2) (-3*PParabolic.intrinsicTime j/2) ∧
       ∃ e : ℝ, 0 < e ∧ ∀ z ∈ G j, e ≤ PParabolic.spatialLength z.1) ∧
      (ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ HasCompactSupport (ψ j) ∧ tsupport (ψ j) ⊆ G j ∧
       (∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ h) ∧
       ∃ V, IsOpen V ∧ F j ⊆ V ∧ EqOn (ψ j) (fun _ => h) V) ∧
      (ContDiff ℝ (⊤ : ℕ∞) (θ j) ∧ HasCompactSupport (θ j) ∧ tsupport (θ j) ⊆ O j ∧
       (∀ z, 0 ≤ θ j z ∧ θ j z ≤ h) ∧
       ∃ V, IsOpen V ∧ K j ⊆ V ∧ EqOn (θ j) (fun _ => h) V) ∧
      (∀ R : ℝ, 0 < R →
        PParabolic.wholeSpaceCapacity hn p (G j ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
          ((hG j).inter_right (isClosed_closure.prod isClosed_univ)) ha ≤
          ENNReal.ofReal (B * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) *
            (PParabolic.intrinsicTime j)^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val))) ∧
      ∃ hOQ : O j ⊆ PParabolic.Capacity.cylinder (d j),
        let dO : PParabolic.CapacityDatum n := {d j with compactSet := O j, isCompact := hO j, subset := hOQ}
        (PParabolic.wholeSpaceCapacity hn p (O j) h (hO j) (div_pos ha (by linarith))).toReal ≤
          (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p.val (Or.inr p.property) dO).toReal ∧
        (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p.val (Or.inr p.property) dO).toReal ≤
          2*Cstar * q j * (r j)^n)
    let Outcome := fun (G O : ℕ → Set (PParabolic.Space n × ℝ)) (ψ θ : ℕ → PParabolic.Space n × ℝ → ℝ) (m : ℕ) =>
      let I := Finset.Icc N m
    let f : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψ else 0
    let g : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI θ else 0
    ∃ R b t₁ t₂ : ℝ, R₀ < R ∧ b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < 0 ∧
      tsupport f ⊆ PParabolic.euclideanBall (3*R) ×ˢ Icc t₁ t₂ ∧
      tsupport g ⊆ PParabolic.euclideanBall (3*R) ×ˢ Icc t₁ t₂ ∧
    ∃ V U : PParabolic.Space n × ℝ → ℝ,
      V (0,0) = 0 ∧
      (∀ z, z.2 ≤ b → V z = 0 ∧ U z = 0) ∧
      (∀ H : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R) h b (max H t₂ + 1) + 3
        ∀ z, z.2 ≤ H →
          V z = (if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) f (x,z.2)).toReal) z.1) ∧
          U z = (if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) (max f g) (x,z.2)).toReal) z.1)) ∧
      U (0,0) ≤ C * ∑ j ∈ I,
        (q j * (r j)^n)^(p.val.val/((n:ℝ)*(p.val.val-2)+p.val.val)) *
          (PParabolic.intrinsicTime j)^(-(n:ℝ)/((n:ℝ)*(p.val.val-2)+p.val.val)) ∧
      (C * ∑ j ∈ I,
        (q j * (r j)^n)^(p.val.val/((n:ℝ)*(p.val.val-2)+p.val.val)) *
          (PParabolic.intrinsicTime j)^(-(n:ℝ)/((n:ℝ)*(p.val.val-2)+p.val.val))) = C * ∑ j ∈ I, q j ∧
      (∀ j ∈ I, q j * (r j)^n =
        (q j)^(((n:ℝ)*(p.val.val-2)+p.val.val)/p.val.val) *
          (PParabolic.intrinsicTime j)^((n:ℝ)/p.val.val)) ∧
      max f g = (if hI : I.Nonempty then I.sup' hI (fun j => max (ψ j) (θ j)) else 0) ∧
      U (0,0) < h/4
    Summable q ∧
    Summable (fun j => q j - PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j) ∧
    C * (∑' j : ℕ, q (j+N)) < h/4 ∧
    (∀ j, N ≤ j → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < q j ∧ q j < a) ∧
    (∀ j, N ≤ j → r j ≤ a ^ ((p.val.val-2)/p.val.val) *
      (PParabolic.intrinsicTime j) ^ (1/p.val.val)) ∧
    ∃ (G O : ℕ → Set (PParabolic.Space n × ℝ)) (ψ θ : ℕ → PParabolic.Space n × ℝ → ℝ)
      (hG : ∀ j, IsCompact (G j)) (hO : ∀ j, IsCompact (O j)),
      (∀ j, N ≤ j → Site G O ψ θ hG hO j) ∧
      (∃ R : ℝ, 0 < R ∧ ∀ j, N ≤ j →
        tsupport (ψ j) ⊆ PParabolic.euclideanBall R ×ˢ Ioo (-5) 0 ∧
        tsupport (θ j) ⊆ PParabolic.euclideanBall R ×ˢ Ioo (-5) 0) ∧
      (∀ m : ℕ, N ≤ m → Outcome G O ψ θ m) ∧
      ∃ (Usrc : {m : ℕ // N ≤ m} → PParabolic.Space n × ℝ → ℝ),
        (∀ m, Usrc m (0,0) < h/4) ∧
        (∀ m, let I := Finset.Icc N m.val
          let f : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψ else 0
          let g : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI θ else 0
          ∃ R b t₁ t₂ : ℝ, R₀ < R ∧ b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < 0 ∧
            tsupport f ⊆ PParabolic.euclideanBall (3*R) ×ˢ Icc t₁ t₂ ∧
            tsupport g ⊆ PParabolic.euclideanBall (3*R) ×ˢ Icc t₁ t₂ ∧
            ∀ H : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R) h b (max H t₂+1)+3
              ∀ z, z.2 ≤ H → Usrc m z =
                (if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
                  (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) (max f g) (x,z.2)).toReal) z.1)) ∧
        ∃ (R : ℝ) (Ustep : ℕ → PParabolic.Space n × ℝ → ℝ),
          0 < R ∧
          (∀ i, N ≤ i → tsupport (ψ i) ⊆ PParabolic.euclideanBall R ×ˢ Ioo (-5) 0 ∧
            tsupport (θ i) ⊆ PParabolic.euclideanBall R ×ˢ Ioo (-5) 0) ∧
          (let χ : ℕ → PParabolic.Space n × ℝ → ℝ := fun i => max (ψ i) (θ i)
           let f : ℕ → PParabolic.Space n × ℝ → ℝ := fun j =>
             (Finset.Icc N (N+j)).sup' ⟨N,Finset.mem_Icc.mpr ⟨le_rfl,Nat.le_add_right N j⟩⟩ (fun i => χ i)
           let H : ℕ → ℝ := fun i => (i:ℝ)+1
           let L : ℕ → ℝ := fun i => PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R h (-6) (H i)+3+(i:ℝ)
           ∀ i j z, z ∈ PParabolic.euclideanBall (L i) ×ˢ Iio (H i) →
             Ustep j z = if z.2 ≤ (-6:ℝ) then 0 else
               (PParabolic.boundedBalayage p.val (PParabolic.Analysis.Comparison.continuationCylinder (L i) (-6)) (f j) h z).toReal) ∧
          (∀ U' : ℕ → PParabolic.Space n × ℝ → ℝ,
          (let χ : ℕ → PParabolic.Space n × ℝ → ℝ := fun i => max (ψ i) (θ i)
           let f : ℕ → PParabolic.Space n × ℝ → ℝ := fun j =>
             (Finset.Icc N (N+j)).sup' ⟨N,Finset.mem_Icc.mpr ⟨le_rfl,Nat.le_add_right N j⟩⟩ (fun i => χ i)
           let H : ℕ → ℝ := fun i => (i:ℝ)+1
           let L : ℕ → ℝ := fun i => PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R h (-6) (H i)+3+(i:ℝ)
           ∀ i j z, z ∈ PParabolic.euclideanBall (L i) ×ˢ Iio (H i) →
             U' j z = if z.2 ≤ (-6:ℝ) then 0 else
               (PParabolic.boundedBalayage p.val (PParabolic.Analysis.Comparison.continuationCylinder (L i) (-6)) (f j) h z).toReal) → U' = Ustep) ∧
          (∀ j z, 0 ≤ Ustep j z ∧ Ustep j z ≤ h) ∧
          (∀ j z, Ustep j z ≤ Ustep (j+1) z) ∧
          (∀ j, Ustep j (0,0) = Usrc ⟨N+j,Nat.le_add_right N j⟩ (0,0)) ∧
          let W : PParabolic.Space n × ℝ → EReal := fun z => ⨆ j : ℕ, (Ustep j z : EReal)
          let u : PParabolic.Space n × ℝ → ℝ := fun z => (W z).toReal
          PParabolic.IsSuperparabolic p.val Set.univ W ∧ (∀ z, (u z : EReal) = W z) ∧ W (0,0) ≤ (h/4 : ℝ) ∧
          W (0,0) = PParabolic.pastEssLiminf Set.univ u ⟨(0,0),Set.mem_univ _⟩ ∧
          (∀ z, PParabolic.spatialLength z.1 ≤ R₀ → -2*PParabolic.Capacity.Necessity.dyadicTime (N:ℤ) < z.2 → -6 < z.2 → z.2 < 0 → z ∉ T.theta → W z = (h:EReal)) ∧
          (∃ x : ℕ → PParabolic.Space n × ℝ, Tendsto x atTop (𝓝 (0,0)) ∧
            ∀ k, x k ∈ T.theta ∧ (x k).2 < 0 ∧ u (x k) < h/2) ∧
          (∀ z, z ∉ T.theta → PParabolic.spatialLength z.1 ≤ R₀ →
            -2 * PParabolic.Capacity.Necessity.dyadicTime (N : ℤ) < z.2 → z.2 < 0 →
            ∃ i : ℕ, N ≤ i ∧ z ∈ T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R₀} ×ˢ
              Icc (-4*PParabolic.Capacity.Necessity.dyadicTime (i:ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime (i:ℤ))) ∧
            ∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧ z ∈ V ∧
              (∀ y ∈ V, max (ψ i y) (θ i y) = h) ∧
              (∀ m, i-N ≤ m → ∀ y ∈ V, Ustep m y = h ∧ W y = (h : EReal))) ∧
          (∀ ξ ∈ frontier T.theta, ξ ∈ PParabolic.euclideanBall (R₀/2) ×ˢ
            Ioo (-2*PParabolic.Capacity.Necessity.dyadicTime (N:ℤ)) (2*PParabolic.Capacity.Necessity.dyadicTime (N:ℤ)) → ξ.2 < 0 →
            (h:EReal) ≤ Filter.liminf W (𝓝[PParabolic.Supersolutions.Internal.Comparison.negativeTimePart T.theta] ξ)) ∧
          h/2 < h ∧
          (∃ x : ℕ → PParabolic.Space n × ℝ, Tendsto x atTop (𝓝 (0,0)) ∧
            (∀ k, x k ∈ T.theta ∧ (x k).2 < 0 ∧ W (x k) < ((h/2:ℝ):EReal)) ∧
            Filter.limsup (fun k => W (x k)) atTop ≤ ((h/2:ℝ):EReal)) ∧
          ¬ PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p.val T.theta ⟨((0:PParabolic.Space n),(0:ℝ)),T.zero_mem_frontier⟩ := by
  classical
  intro hW L Cstar B
  obtain ⟨A,hA,C,hC,hmain⟩ := PParabolic.Boundary.Internal.Necessity.necessity_regular_eventual_complement_source hn p
  refine ⟨A,hA,C,hC,?_⟩
  intro T hTL hTC a R₀ ha hR₀ hω
  obtain ⟨N,hN,q,hq,hqs,hdiff,hbudget,hstrict,hrad,G,O,ψ,θ,hG,hO,hsite,hsupport,hout,
    Usrc,hsmall,hpin,R,Ustep,hR,hband,hlocal,hunique,hbound,hmono,heqOrigin,
    hsuper,hcoe,hsmallE,hcanonical,hcontact,hseq,hlocalcontact⟩ := hmain T hTL hTC a R₀ ha hR₀ hω
  obtain ⟨x,hxlim,hx⟩ := hseq
  let W : PParabolic.Space n × ℝ → EReal := fun z => ⨆ j : ℕ, (Ustep j z : EReal)
  have hh : 0 < a/A := div_pos ha (by linarith)
  have hnonneg : ∀ z ∈ PParabolic.Supersolutions.Internal.Comparison.negativeTimePart T.theta, (0:EReal) ≤ W z := by
    intro z _
    exact (EReal.coe_nonneg.mpr (hbound 0 z).1).trans (le_iSup (fun j => (Ustep j z : EReal)) 0)
  have hupper : ∃ M : ℝ, ∀ z ∈ PParabolic.Supersolutions.Internal.Comparison.negativeTimePart T.theta, W z ≤ (M:EReal) := by
    refine ⟨a/A,?_⟩
    intro z _
    exact iSup_le fun j => EReal.coe_le_coe_iff.mpr (hbound j z).2
  have hbd : ∀ ξ, ξ ∉ T.theta → PParabolic.spatialLength ξ.1 ≤ R₀ →
      -2*PParabolic.Capacity.Necessity.dyadicTime (N:ℤ) < ξ.2 → ξ.2 < 0 → ξ ∈ (Set.univ : Set (PParabolic.Space n × ℝ)) ∧ W ξ = ((a/A):EReal) := by
    intro ξ hξ hξR hξt hξ0
    obtain ⟨i,hi,hmem,V,hV,hξV,hψ,hval⟩ := hlocalcontact ξ hξ hξR hξt hξ0
    exact ⟨Set.mem_univ ξ,(hval (i-N) le_rfl ξ hξV).2⟩
  have hxneg : ∀ k, x k ∈ PParabolic.Supersolutions.Internal.Comparison.negativeTimePart T.theta := by
    intro k
    exact ⟨(hx k).1,(hx k).2.1⟩
  have hxsmall : ∀ k, W (x k) < (((a/A)/2:ℝ):EReal) := by
    intro k
    have heq : ((W (x k)).toReal : EReal) = W (x k) := by simpa [W] using hcoe (x k)
    rw [← heq]
    exact EReal.coe_lt_coe_iff.mpr (hx k).2.2
  have hpResult := PParabolic.Boundary.Internal.Necessity.perron_on_source_window hn p.val (Or.inr p.property) T.theta Set.univ T.isOpen T.isBounded
    T.zero_mem_frontier W hsuper (Set.subset_univ _) hnonneg hupper (a/A) R₀ (PParabolic.Capacity.Necessity.dyadicTime (N:ℤ))
    hh hR₀ (PParabolic.Capacity.Internal.Necessity.dyadicTime_pos (N:ℤ)) hbd x hxneg hxlim hxsmall
  have hboundary := Wiener.Necessity.source_window_boundary T.theta Set.univ T.isOpen W hsuper (Set.subset_univ _)
    (a/A) R₀ (PParabolic.Capacity.Necessity.dyadicTime (N:ℤ)) hR₀ hbd
  refine ⟨N,hN,q,hq,hqs,hdiff,hbudget,hstrict,hrad,G,O,ψ,θ,hG,hO,hsite,hsupport,hout,
    Usrc,hsmall,hpin,R,Ustep,hR,hband,hlocal,hunique,hbound,hmono,heqOrigin,
    hsuper,hcoe,hsmallE,hcanonical,hcontact,⟨x,hxlim,hx⟩,hlocalcontact,hboundary,by linarith,
    ⟨x,hxlim,?_,hpResult.1⟩,hpResult.2⟩
  intro k
  exact ⟨(hx k).1,(hx k).2.1,hxsmall k⟩

theorem _root_.PParabolic.Boundary.Internal.Necessity.necessity_singular_perron_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpc : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val < 2) :
    let hrec := PParabolic.exists_capacitaryReception n hn p (Or.inl ⟨hpc,hp2⟩)
    let L := Classical.choose hrec
    let Cstar := Classical.choose (Classical.choose_spec hrec)
    ∃ C0 : ℝ, 0 < C0 ∧
    ∀ (T : PParabolic.IntrinsicData n p), T.scale = L → T.threshold = Cstar →
    ∀ (a R0 : ℝ) (ha : 0 < a), 0 < R0 →
    Summable (fun j : ℕ => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc,hp2⟩) T a ha j) →
    let ε : ℝ := 1/4
    ∃ (N : ℕ) (R b c : ℝ) (ψ : ℕ → PParabolic.Space n × ℝ → ℝ) (hbc : b < c),
      1 ≤ N ∧ R0 < R ∧ b < PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2) ∧ b < c ∧ 0 < c ∧
      IsCompact (closure T.theta ∩ {z : PParabolic.Space n × ℝ | z.2 ≤ 0}) ∧
      (closure T.theta ∩ {z : PParabolic.Space n × ℝ | z.2 ≤ 0}) ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c ∧
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
        tsupport (ψ i) ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c ∩ {y : PParabolic.Space n × ℝ | y.2 < 0} ∧
        (∀ y, 0 ≤ ψ i y ∧ ψ i y ≤ a) ∧
        ∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧
          T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
            Icc (-4*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ))) ⊆ V ∧
          ∀ y ∈ V, ψ i y = a) ∧
      (let hpStanding : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val := Or.inl ⟨hpc,hp2⟩
      let d : ℕ → ℝ := fun i => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hpStanding T a ha (i+N) + (1/2:ℝ)^(i+N)
      let K : ℝ := 2 / (PParabolic.Capacity.Necessity.regularizationAlpha p.val * PParabolic.Capacity.Necessity.regularizationGamma p.val)
      let base : ℤ := (N:ℤ)-1
      let bseq : ℕ → ℝ := fun k => PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d k
      let β : ℤ → ℝ := fun j => bseq (j-base).toNat
      let r : ℤ → ℝ := fun j => PParabolic.Capacity.Necessity.intrinsicRadius p.val (β j) j
      let θ : ℝ := (2:ℝ)^((-1:ℝ)/(2*p.val))
      let hθ0 : 0 < θ := Real.rpow_pos_of_pos (by norm_num) _
      let hθ1 : θ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
        (div_neg_of_neg_of_pos (by norm_num) (mul_pos (by norm_num) p.pos))
      let hstep := PParabolic.Boundary.Internal.Legacy.Necessity.exists_one_step_excess_estimate_with_penalized_applications n hn p hpc hp2 θ hθ0 hθ1
      let levels := PParabolic.Boundary.Necessity.intrinsicSequence n N p.val C0 (Classical.choose hstep) β r
      let Cnorm : ℝ := C0 / (((2:ℝ)^(-3/(2*p.val)))^n * (volume (PParabolic.euclideanBall (n := n) 1)).toReal)
      Summable bseq ∧ (∀ k, 0 < bseq k ∧
        PParabolic.Capacity.Necessity.regularizationAlpha p.val*bseq k ≤ bseq (k+1) ∧
        bseq (k+1) ≤ (PParabolic.Capacity.Necessity.regularizationAlpha p.val)⁻¹*bseq k) ∧
      (∀ k : ℕ, 0 < PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) (base+k)) ∧
      Tendsto (fun k : ℕ => PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) (base+k)) atTop (𝓝 0) ∧
      Antitone (fun k : ℕ => PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) (base+k)) ∧
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
        tsupport (ψ i) ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c ∩ {y : PParabolic.Space n × ℝ | y.2 < 0} ∧
        (∀ y, 0 ≤ ψ i y ∧ ψ i y ≤ a) ∧
        ∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧
          T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
            Icc (-4*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ))) ⊆ V ∧
          ∀ y ∈ V, ψ i y = a) ∧
      (∀ k, closure (PParabolic.euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) (base+k))) ×ˢ
        Icc (PParabolic.Boundary.Necessity.iterationTime (base+k-1)) (PParabolic.Boundary.Necessity.iterationTime (base+k)) ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c) ∧
      (∀ k, closure (PParabolic.euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq (k+1)) (base+(k+1)))) ×ˢ
        {PParabolic.Boundary.Necessity.iterationTime (base+k)} ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c) ∧
      (∀ (k m : ℕ), AEStronglyMeasurable (fun x =>
        (PParabolic.boundedBalayage p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
          (fun z => (Finset.Icc 0 m).sup' ⟨0,Finset.mem_Icc.mpr ⟨le_rfl,Nat.zero_le m⟩⟩
            (fun i => ψ i z)) a (x,PParabolic.Boundary.Necessity.iterationTime (base+k))).toReal)
        (volume.restrict (PParabolic.euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq (k+1)) (base+(k+1)))))) ∧
      (∀ k : ℕ, let j : ℤ := base+k
        let radius := PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq (k+1)) (base+(k+1))
        let Ulim : PParabolic.Space n × ℝ → EReal := fun z => ⨆ m : ℕ,
          (((PParabolic.boundedBalayage p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
            (fun y => (Finset.Icc 0 m).sup' ⟨0,Finset.mem_Icc.mpr ⟨le_rfl,Nat.zero_le m⟩⟩
              (fun i => ψ i y)) a z).toReal : ℝ) : EReal)
        IntegrableOn (fun x => (Ulim (x,PParabolic.Boundary.Necessity.iterationTime j)).toReal) (PParabolic.euclideanBall (n := n) radius) volume ∧
        (∫ x in PParabolic.euclideanBall (n := n) radius, (Ulim (x,PParabolic.Boundary.Necessity.iterationTime j)).toReal) /
          (volume (PParabolic.euclideanBall (n := n) radius)).toReal ≤ levels ⟨j,by omega⟩ + Cnorm*bseq k ∧
        levels ⟨j,by omega⟩ + Cnorm*bseq k < ε*a) ∧
      (∃ K : ℕ, ∀ k ≥ K,
        (∀ x ∈ PParabolic.euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq (k+1)) (base+(k+1))), PParabolic.spatialLength x < R0/2) ∧
        (-2*PParabolic.Capacity.Necessity.dyadicTime (N:ℤ) < PParabolic.Boundary.Necessity.iterationTime (base+k) ∧ PParabolic.Boundary.Necessity.iterationTime (base+k) < 0) ∧
        ∀ x ∈ PParabolic.euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq (k+1)) (base+(k+1))),
          (x,PParabolic.Boundary.Necessity.iterationTime (base+k)) ∉ T.theta →
          ∃ i : ℕ, N ≤ i ∧ (x,PParabolic.Boundary.Necessity.iterationTime (base+k)) ∈ T.thetaᶜ ∩
            ({y : PParabolic.Space n | PParabolic.spatialLength y ≤ R0} ×ˢ
              Icc (-4*PParabolic.Capacity.Necessity.dyadicTime (i:ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime (i:ℤ)))) ∧
      Monotone levels ∧ (∀ j, 0 ≤ levels j) ∧
      (∀ (k : ℕ), levels ⟨base+k,by omega⟩ < ε*a/2 ∧ Cnorm*bseq k < ε*a/2) ∧
      ∀ m : ℕ, let I := Finset.Icc 0 m
        let hI : I.Nonempty := ⟨0,Finset.mem_Icc.mpr ⟨le_rfl,Nat.zero_le m⟩⟩
        let ψmax := I.sup' hI ψ
        ∃ (P : ℕ → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b c) (u g : ℕ → PParabolic.Space n × ℝ → ℝ),
          (∀ q, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
            (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hpStanding) hbc
            0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (q+1) ψmax) (P q)) ∧
          (∀ q, ContinuousOn (u q) (PParabolic.Analysis.Comparison.continuationCylinder R b)) ∧
          (∀ q y, y ∈ PParabolic.Analysis.Comparison.continuationCylinder R b → 0 ≤ u q y ∧ u q y ≤ a) ∧
          (∀ q, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b c,
            (fun x => u q (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] (P q).interior t) ∧
          (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c →
            TendstoUniformlyOn (fun q y => u q y)
              (fun y => (PParabolic.boundedBalayage p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c) ψmax a y).toReal)
              atTop K) ∧
          (∀ q k, ∀ y ∈ PParabolic.euclideanBall (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) (base+k)) ×ˢ
            Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime (base+k)) (-2*PParabolic.Capacity.Necessity.dyadicTime (base+k)),
            g q y = ((q+1:ℕ):ℝ)*max (ψmax y-u q y) 0) ∧
          (∀ q (hb0 : b ≤ PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2)) (h0c : PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2) ≤ c),
            P q ⟨PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2),⟨hb0,h0c⟩⟩ = 0) ∧
          (∀ q k, (∫ y in PParabolic.euclideanBall (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) (base+k)) ×ˢ
            Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime (base+k)) (-2*PParabolic.Capacity.Necessity.dyadicTime (base+k)),
            g q y ∂(volume.prod volume)) ≤ C0*bseq k*(PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) (base+k))^n) ∧
          (∀ (q k : ℕ), let j : ℤ := base+k
            (∫ x in PParabolic.euclideanBall (n := n) (r (j+1)),
              max (u q (x,PParabolic.Boundary.Necessity.iterationTime j)-levels ⟨j,by omega⟩) 0) ≤ C0*bseq k*(r j)^n) ∧
          ∀ (k : ℕ), let j : ℤ := base+k
            let M : ℝ := ∫ x in PParabolic.euclideanBall (n := n) (r (j+1)),
              max ((PParabolic.boundedBalayage p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c) ψmax a
                (x,PParabolic.Boundary.Necessity.iterationTime j)).toReal-levels ⟨j,by omega⟩) 0
            M ≤ C0*bseq k*(r j)^n ∧
            M/(volume (PParabolic.euclideanBall (n := n) (r (j+1)))).toReal ≤ Cnorm*bseq k ∧
            M/(volume (PParabolic.euclideanBall (n := n) (r (j+1)))).toReal < ε*a/2) ∧
      let Q := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c
      let ψmax : ℕ → PParabolic.Space n × ℝ → ℝ := fun m z =>
        (Finset.Icc 0 m).sup' ⟨0, Finset.mem_Icc.mpr ⟨le_rfl,Nat.zero_le m⟩⟩ (fun i => ψ i z)
      let U : ℕ → PParabolic.Space n × ℝ → ℝ := fun m z => (PParabolic.boundedBalayage p Q (ψmax m) a z).toReal
      let Ulim : PParabolic.Space n × ℝ → EReal := fun z => ⨆ m : ℕ, (U m z : EReal)
      PParabolic.IsSuperparabolic p Q Ulim ∧
      (∀ z ∈ Q, (0 : EReal) ≤ Ulim z ∧ Ulim z ≤ (a : EReal)) ∧
      (∀ m z, z ∈ Q → U m z ≤ U (m+1) z) ∧
      (∀ m z, z ∈ Q → 0 ≤ U m z ∧ U m z ≤ a) ∧
      (∀ m z, z ∈ Q → (U m z : EReal) = PParabolic.boundedBalayage p Q (ψmax m) a z) ∧
      (∀ z ∈ Q, Tendsto (fun m => U m z) atTop (𝓝 (Ulim z).toReal)) ∧
      (∀ i, ∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧
        T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
          Icc (-4*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ))) ⊆ V ∧
        V ⊆ Q ∧ ∀ m, i ≤ m → ∀ z ∈ Q ∩ V, U m z = a ∧ Ulim z = (a : EReal)) ∧
      (let hpStanding : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val := Or.inl ⟨hpc,hp2⟩
       let d : ℕ → ℝ := fun i => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hpStanding T a ha (i+N) + (1/2:ℝ)^(i+N)
       let K : ℝ := 2 / (PParabolic.Capacity.Necessity.regularizationAlpha p.val * PParabolic.Capacity.Necessity.regularizationGamma p.val)
       let base : ℤ := (N:ℤ)-1
       let bseq : ℕ → ℝ := fun k => PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d k
       ∀ k : ℕ, let S := closure (PParabolic.euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) (base+k))) ×ˢ
         {PParabolic.Boundary.Necessity.iterationTime (base+k)}
         IsCompact S ∧ S ⊆ Q) ∧
      (∀ m : ℕ, ∃ v : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn v (closure (PParabolic.euclideanBall R) ×ˢ Icc b c) ∧
        (∀ x ∈ closure (PParabolic.euclideanBall R), v (x,b) = 0) ∧
        (∀ x ∈ frontier (PParabolic.euclideanBall R), ∀ t ∈ Icc b c, v (x,t) = 0) ∧
        ∀ z ∈ Q, U m z = v z) ∧
      ∃ z : ℕ → PParabolic.Space n × ℝ, (∀ k, z k ∈ T.theta ∧ z k ∈ Q ∧ (z k).2 < 0 ∧
        (Ulim (z k)).toReal < ε*a ∧ Ulim (z k) < (ε*a : EReal)) ∧
        Tendsto z atTop (𝓝 (0,0)) ∧
      (∀ x, x ∉ T.theta → PParabolic.spatialLength x.1 ≤ R0 →
        -2 * PParabolic.Capacity.Necessity.dyadicTime (N : ℤ) < x.2 → x.2 < 0 →
        ∃ W : Set (PParabolic.Space n × ℝ), IsOpen W ∧ x ∈ W ∧ W ⊆ Q ∧
          ∀ y ∈ W, Ulim y = (a : EReal)) ∧
      ∃ (ψ' : ℕ → PParabolic.Space n × ℝ → ℝ) (U' : ℕ → PParabolic.Space n × ℝ → ℝ)
        (V : PParabolic.Space n × ℝ → EReal), ψ' = ψ ∧ U' = U ∧ V = Ulim ∧
        PParabolic.IsSuperparabolic p Q V ∧
        (∀ y ∈ Q, (0 : EReal) ≤ V y ∧ V y ≤ (a : EReal)) ∧
      (∀ x, x ∉ T.theta → PParabolic.spatialLength x.1 ≤ R0 →
        -2 * PParabolic.Capacity.Necessity.dyadicTime (N : ℤ) < x.2 → x.2 < 0 →
        ∃ i : ℕ, N ≤ i ∧
          x ∈ T.thetaᶜ ∩ ({y : PParabolic.Space n | PParabolic.spatialLength y ≤ R0} ×ˢ
            Icc (-4*PParabolic.Capacity.Necessity.dyadicTime (i:ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime (i:ℤ))) ∧
          ∃ W : Set (PParabolic.Space n × ℝ), IsOpen W ∧ x ∈ W ∧ W ⊆ Q ∧
          (∀ y ∈ W, ψ (i-N) y = a) ∧
          (∀ m, i-N ≤ m → ∀ y ∈ W, U m y = a ∧ Ulim y = (a : EReal))) ∧
      (∀ ξ ∈ frontier T.theta, ξ ∈ PParabolic.euclideanBall (R0/2) ×ˢ
        Ioo (-2*PParabolic.Capacity.Necessity.dyadicTime (N:ℤ)) (2*PParabolic.Capacity.Necessity.dyadicTime (N:ℤ)) → ξ.2 < 0 →
        (a:EReal) ≤ Filter.liminf Ulim (𝓝[PParabolic.Supersolutions.Internal.Comparison.negativeTimePart T.theta] ξ)) ∧
      a/2 < a ∧
      (∃ w : ℕ → PParabolic.Space n × ℝ, Tendsto w atTop (𝓝 (0,0)) ∧
        (∀ k, w k ∈ T.theta ∧ (w k).2 < 0 ∧ Ulim (w k) < ((a/2:ℝ):EReal)) ∧
        Filter.limsup (fun k => Ulim (w k)) atTop ≤ ((a/2:ℝ):EReal)) ∧
      ¬ PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p T.theta ⟨((0:PParabolic.Space n),(0:ℝ)),T.zero_mem_frontier⟩ := by
  classical
  dsimp only
  obtain ⟨C0,hC0,hmain⟩ := PParabolic.Boundary.Internal.Necessity.necessity_singular_eventual_contact_source hn p hpc hp2
  refine ⟨C0,hC0,?_⟩
  intro T hscale hthreshold a R0 ha hR0 hω
  obtain ⟨N,R,b,c,ψ,hbc,hN,hR,hb,hbc2,hc,hcompact,hTheta,hψ,hfields,
    hsuper,hbound,hmon,hUb,hident,hconv,hcontact,hcompactSlices,hpaths,z,hz,hzlim,hcover,
    ψ',U',V,hψeq,hUeq,hVeq,hVsuper,hVbound,hbands⟩ := hmain T hscale hthreshold a R0 ha hR0 hω
  let Q := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b c
  let f : ℕ → PParabolic.Space n × ℝ → ℝ := fun m y =>
    (Finset.Icc 0 m).sup' ⟨0,Finset.mem_Icc.mpr ⟨le_rfl,Nat.zero_le m⟩⟩ (fun i => ψ i y)
  let U : ℕ → PParabolic.Space n × ℝ → ℝ := fun m y => (PParabolic.boundedBalayage p Q (f m) a y).toReal
  let Ulim : PParabolic.Space n × ℝ → EReal := fun y => ⨆ m, (U m y : EReal)
  have hsub : PParabolic.Supersolutions.Internal.Comparison.negativeTimePart T.theta ⊆ Q := by
    intro y hy
    apply hTheta
    refine ⟨subset_closure hy.1, ?_⟩
    change y.2 ≤ 0
    exact le_of_lt hy.2
  have hnonneg : ∀ y ∈ PParabolic.Supersolutions.Internal.Comparison.negativeTimePart T.theta, (0:EReal) ≤ Ulim y := by
    intro y hy
    exact (hbound y (hsub hy)).1
  have hupper : ∃ M : ℝ, ∀ y ∈ PParabolic.Supersolutions.Internal.Comparison.negativeTimePart T.theta, Ulim y ≤ (M:EReal) := by
    refine ⟨a,?_⟩
    intro y hy
    exact (hbound y (hsub hy)).2
  have hbd : ∀ ξ, ξ ∉ T.theta → PParabolic.spatialLength ξ.1 ≤ R0 →
      -2*PParabolic.Capacity.Necessity.dyadicTime (N:ℤ) < ξ.2 → ξ.2 < 0 → ξ ∈ Q ∧ Ulim ξ = (a:EReal) := by
    intro ξ hξ hξR hξt hξ0
    obtain ⟨X,hX,hξX,hXQ,hval⟩ := hcover ξ hξ hξR hξt hξ0
    exact ⟨hXQ hξX,hval ξ hξX⟩
  have hzneg : ∀ k, z k ∈ PParabolic.Supersolutions.Internal.Comparison.negativeTimePart T.theta := by
    intro k
    exact ⟨(hz k).1,(hz k).2.2.1⟩
  have hzsmall : ∀ k, Ulim (z k) < ((a/2:ℝ):EReal) := by
    intro k
    have hlt : (1/4:ℝ)*a < a/2 := by linarith
    exact (hz k).2.2.2.2.trans (EReal.coe_lt_coe_iff.mpr hlt)
  have hpResult := PParabolic.Boundary.Internal.Necessity.perron_on_source_window hn p (Or.inl ⟨hpc,hp2⟩) T.theta Q T.isOpen T.isBounded
    T.zero_mem_frontier Ulim hsuper hsub hnonneg hupper a R0 (PParabolic.Capacity.Necessity.dyadicTime (N:ℤ))
    ha hR0 (PParabolic.Capacity.Internal.Necessity.dyadicTime_pos (N:ℤ)) hbd z hzneg hzlim hzsmall
  have hboundary := Wiener.Necessity.source_window_boundary T.theta Q T.isOpen Ulim hsuper hsub a R0
    (PParabolic.Capacity.Necessity.dyadicTime (N:ℤ)) hR0 hbd
  refine ⟨N,R,b,c,ψ,hbc,hN,hR,hb,hbc2,hc,hcompact,hTheta,hψ,hfields,
    hsuper,hbound,hmon,hUb,hident,hconv,hcontact,hcompactSlices,hpaths,z,hz,hzlim,hcover,
    ψ',U',V,hψeq,hUeq,hVeq,hVsuper,hVbound,hbands,hboundary,by linarith,
    ⟨z,hzlim,?_,hpResult.1⟩,hpResult.2⟩
  intro k
  exact ⟨(hz k).1,(hz k).2.2.1,hzsmall k⟩


/-- For p_c < p < 2 and dimension at least two, summability of the intrinsic Wiener terms at one
positive height for the stated scale and threshold gives Perron irregularity at the origin
(`prop:necessity`). -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.necessity_singular_perron_pointwise_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpc : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val < 2) :
    let hrec := PParabolic.exists_capacitaryReception n hn p (Or.inl ⟨hpc,hp2⟩)
    let L := Classical.choose hrec
    let Cstar := Classical.choose (Classical.choose_spec hrec)
    ∀ (T : PParabolic.IntrinsicData n p), T.scale = L → T.threshold = Cstar →
    ∀ (a R0 : ℝ) (ha : 0 < a), 0 < R0 →
    Summable (fun j : ℕ => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc,hp2⟩) T a ha j) →
    ¬ PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p T.theta ⟨((0:PParabolic.Space n),(0:ℝ)),T.zero_mem_frontier⟩ := by
  classical
  dsimp only
  intro T _hL hC a R0 ha hR0 hω
  obtain ⟨_C0, _hC0, hfs⟩ :=
    PParabolic.Boundary.Internal.Necessity.singular_tail_pointwise_finite_small_source hn p hpc hp2
  obtain ⟨N, R, b, c, ψ, _hN, hR, hb, hbc, hc, hTheta, hψ, hrest⟩ := hfs T hC a R0 ha hR0 hω
  dsimp only at hrest
  obtain ⟨_hsum, hCsmall, hpoint⟩ := hrest
  obtain ⟨hsuperm, hmono, hbound, hcontact⟩ :=
    PParabolic.Boundary.Internal.Necessity.singular_fixed_tail_supremum_source
      hn p hpc hp2 T.theta N R0 R b c a hR0 hR hbc ha ψ hψ
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c
  have hQ : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  let U : ℕ → PParabolic.Space n × ℝ → ℝ := fun m z =>
    (PParabolic.boundedBalayage p Q
      (fun y => (Finset.Icc 0 m).sup' ⟨0,Finset.mem_Icc.mpr ⟨le_rfl,Nat.zero_le m⟩⟩ (fun i => ψ i y)) a z).toReal
  let Ulim : PParabolic.Space n × ℝ → EReal := fun z => ⨆ m : ℕ, (U m z : EReal)
  -- The pointwise supremum is superparabolic and has the past representative on Q.
  have hsup := PParabolic.Boundary.Internal.Necessity.bounded_pointwise_increasing_supremum_source
    hn p (Or.inl ⟨hpc, hp2⟩) Q hQ (fun m z => (U m z : EReal)) a ha.le hsuperm
    (fun m z hz => EReal.coe_le_coe_iff.mpr (hmono m z hz))
    (fun m z hz => ⟨EReal.coe_le_coe_iff.mpr (hbound m z hz).1, EReal.coe_le_coe_iff.mpr (hbound m z hz).2⟩)
  have hUlimQ : ∀ z ∈ Q, (0 : EReal) ≤ Ulim z ∧ Ulim z ≤ (a : EReal) := by
    intro z hz
    refine ⟨le_iSup_of_le 0 (EReal.coe_le_coe_iff.mpr (hbound 0 z hz).1), iSup_le fun m => ?_⟩
    exact EReal.coe_le_coe_iff.mpr (hbound m z hz).2
  let u : PParabolic.Space n × ℝ → ℝ := fun z => (Ulim z).toReal
  have hcoe : ∀ z ∈ Q, (u z : EReal) = Ulim z := by
    intro z hz
    have h0 := (hUlimQ z hz).1
    have h1 := (hUlimQ z hz).2
    exact EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top a) h1)
      (ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0) h0)
  have hneg : PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2) < 0 := by
    have := PParabolic.Capacity.Internal.Necessity.dyadicTime_pos ((N:ℤ)-2)
    simp only [PParabolic.Boundary.Necessity.iterationTime]
    linarith
  have h0Q : ((0 : PParabolic.Space n), (0 : ℝ)) ∈ Q := by
    refine ⟨?_, ?_, hc⟩
    · change PParabolic.spatialLength (0 : PParabolic.Space n) < R
      simpa [PParabolic.Analysis.spatialLength_eq_norm] using hR0.trans hR
    · change b < (0 : ℝ)
      linarith
  -- The common bound for the finite potentials bounds their supremum at the origin.
  have hsmallE : Ulim ((0 : PParabolic.Space n), (0 : ℝ)) ≤ ((a/4 : ℝ) : EReal) := by
    apply iSup_le
    intro m
    exact EReal.coe_le_coe_iff.mpr ((hpoint m).trans hCsmall.le)
  have hsmall : u ((0 : PParabolic.Space n), (0 : ℝ)) ≤ a/4 := by
    apply EReal.coe_le_coe_iff.mp
    rw [hcoe _ h0Q]
    exact hsmallE
  have hcan : (u ((0 : PParabolic.Space n), (0 : ℝ)) : EReal) = PParabolic.pastEssLiminf Q u ⟨_, h0Q⟩ :=
    (hcoe _ h0Q).trans (hsup.2 _ h0Q)
  -- Complementary points near the origin have value a.
  let V : Set (PParabolic.Space n × ℝ) :=
    PParabolic.euclideanBall R0 ×ˢ Ioi (-2*PParabolic.Capacity.Necessity.dyadicTime (N:ℤ))
  have hV : IsOpen V := (PParabolic.Analysis.isOpen_euclideanBall R0).prod isOpen_Ioi
  have hzV : ((0 : PParabolic.Space n), (0 : ℝ)) ∈ V := by
    refine ⟨?_, ?_⟩
    · change PParabolic.spatialLength (0 : PParabolic.Space n) < R0
      simpa [PParabolic.Analysis.spatialLength_eq_norm] using hR0
    · have := PParabolic.Capacity.Internal.Necessity.dyadicTime_pos (N:ℤ)
      change -2*PParabolic.Capacity.Necessity.dyadicTime (N:ℤ) < (0:ℝ)
      linarith
  have hbd : ∀ ξ, ξ ∉ T.theta → PParabolic.spatialLength ξ.1 ≤ R0 →
      -2*PParabolic.Capacity.Necessity.dyadicTime (N:ℤ) < ξ.2 → ξ.2 < 0 → ξ ∈ Q ∧ Ulim ξ = (a:EReal) := by
    intro ξ hξ hξR hξt hξ0
    obtain ⟨W, _hW, hξW, hWQ, hval⟩ := hcontact ξ hξ hξR hξt hξ0
    exact ⟨hWQ hξW, hval ξ hξW⟩
  have hcontactReal : ∀ y ∈ V ∩ Q, y.2 < 0 → y ∉ T.theta → u y = a := by
    intro y hy ht hout
    have hval := (hbd y hout (le_of_lt hy.1.1) hy.1.2 ht).2
    apply EReal.coe_injective
    rw [hcoe y hy.2, hval]
  obtain ⟨x, hxlim, hx⟩ :=
    PParabolic.Boundary.Internal.Necessity.past_canonical_interior_sequence_on
      Q hQ u _ h0Q T.theta V hV hzV a ha hcan hsmall hcontactReal
  -- Apply the Perron comparison on the negative-time part of Θ.
  have hsub : PParabolic.Supersolutions.Internal.Comparison.negativeTimePart T.theta ⊆ Q := by
    intro y hy
    exact hTheta y (subset_closure hy.1) (le_of_lt hy.2)
  have hnonneg : ∀ y ∈ PParabolic.Supersolutions.Internal.Comparison.negativeTimePart T.theta, (0:EReal) ≤ Ulim y :=
    fun y hy => (hUlimQ y (hsub hy)).1
  have hupper : ∃ M : ℝ, ∀ y ∈ PParabolic.Supersolutions.Internal.Comparison.negativeTimePart T.theta, Ulim y ≤ (M:EReal) :=
    ⟨a, fun y hy => (hUlimQ y (hsub hy)).2⟩
  have hxneg : ∀ k, x k ∈ PParabolic.Supersolutions.Internal.Comparison.negativeTimePart T.theta :=
    fun k => ⟨(hx k).1, (hx k).2.2.1⟩
  have hxsmall : ∀ k, Ulim (x k) < ((a/2:ℝ):EReal) := by
    intro k
    rw [← hcoe (x k) (hx k).2.1]
    exact EReal.coe_lt_coe_iff.mpr (hx k).2.2.2
  exact (PParabolic.Boundary.Internal.Necessity.perron_on_source_window
    hn p (Or.inl ⟨hpc, hp2⟩) T.theta Q T.isOpen T.isBounded T.zero_mem_frontier
    Ulim hsup.1 hsub hnonneg hupper a R0 (PParabolic.Capacity.Necessity.dyadicTime (N : ℤ))
    ha hR0 (PParabolic.Capacity.Internal.Necessity.dyadicTime_pos (N : ℤ)) hbd x hxneg hxlim hxsmall).2

/-- The source-window Perron application in both ranges. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.necessity_perron_comparison_both_ranges {n : ℕ} (hn : 2 ≤ n) :
  (∀ p : {p : PParabolic.Exponent // 2 < p.val},
    let hW := PParabolic.Boundary.Necessity.remainder_waiting_to_staged_statement hn p
    let L := PParabolic.Boundary.Necessity.upperMainGrowthScale hn p hW
    let Cstar := PParabolic.Boundary.Necessity.upperMainGrowthThreshold hn p hW
    let B := PParabolic.Boundary.Internal.Necessity.upperMainSourceGrowthCoefficient hn p hW
    ∃ (A : ℝ) (hA : 1 < A) (C : ℝ) (_hC : 0 < C),
    ∀ (T : PParabolic.IntrinsicData n p.val), T.scale = L → T.threshold = Cstar →
    ∀ (a R₀ : ℝ) (ha : 0 < a), 0 < R₀ →
    Summable (fun j => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j) →
    ∃ (N : ℕ) (_hN : 1 ≤ N) (q : ℕ → ℝ) (hq : ∀ j, 0 < q j),
    let h := a/A
    let r : ℕ → ℝ := fun j => PParabolic.intrinsicRadius p.val j (q j) (hq j)
    let E : ℕ → Set (PParabolic.Space n × ℝ) := fun j => T.thetaᶜ ∩
      (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j))
    let F := fun j => PParabolic.Capacity.Internal.Necessity.outerRemainder (E j) (r j)
    let K := fun j => PParabolic.Capacity.Internal.Necessity.innerCore (E j) (r j)
    let d := fun j => PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j (q j) (hq j)
    let Site := fun (G O : ℕ → Set (PParabolic.Space n × ℝ)) (ψ θ : ℕ → PParabolic.Space n × ℝ → ℝ)
      (hG : ∀ j, IsCompact (G j)) (hO : ∀ j, IsCompact (O j)) (j : ℕ) =>
    ((F j ⊆ interior (G j) ∧ K j ⊆ interior (O j) ∧
       G j ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-9*PParabolic.intrinsicTime j/2) (-3*PParabolic.intrinsicTime j/2) ∧
       O j ⊆ PParabolic.euclideanBall (2*r j) ×ˢ Icc (-9*PParabolic.intrinsicTime j/2) (-3*PParabolic.intrinsicTime j/2) ∧
       ∃ e : ℝ, 0 < e ∧ ∀ z ∈ G j, e ≤ PParabolic.spatialLength z.1) ∧
      (ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ HasCompactSupport (ψ j) ∧ tsupport (ψ j) ⊆ G j ∧
       (∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ h) ∧
       ∃ V, IsOpen V ∧ F j ⊆ V ∧ EqOn (ψ j) (fun _ => h) V) ∧
      (ContDiff ℝ (⊤ : ℕ∞) (θ j) ∧ HasCompactSupport (θ j) ∧ tsupport (θ j) ⊆ O j ∧
       (∀ z, 0 ≤ θ j z ∧ θ j z ≤ h) ∧
       ∃ V, IsOpen V ∧ K j ⊆ V ∧ EqOn (θ j) (fun _ => h) V) ∧
      (∀ R : ℝ, 0 < R →
        PParabolic.wholeSpaceCapacity hn p (G j ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
          ((hG j).inter_right (isClosed_closure.prod isClosed_univ)) ha ≤
          ENNReal.ofReal (B * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) *
            (PParabolic.intrinsicTime j)^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val))) ∧
      ∃ hOQ : O j ⊆ PParabolic.Capacity.cylinder (d j),
        let dO : PParabolic.CapacityDatum n := {d j with compactSet := O j, isCompact := hO j, subset := hOQ}
        (PParabolic.wholeSpaceCapacity hn p (O j) h (hO j) (div_pos ha (by linarith))).toReal ≤
          (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p.val (Or.inr p.property) dO).toReal ∧
        (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p.val (Or.inr p.property) dO).toReal ≤
          2*Cstar * q j * (r j)^n)
    let Outcome := fun (G O : ℕ → Set (PParabolic.Space n × ℝ)) (ψ θ : ℕ → PParabolic.Space n × ℝ → ℝ) (m : ℕ) =>
      let I := Finset.Icc N m
    let f : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψ else 0
    let g : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI θ else 0
    ∃ R b t₁ t₂ : ℝ, R₀ < R ∧ b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < 0 ∧
      tsupport f ⊆ PParabolic.euclideanBall (3*R) ×ˢ Icc t₁ t₂ ∧
      tsupport g ⊆ PParabolic.euclideanBall (3*R) ×ˢ Icc t₁ t₂ ∧
    ∃ V U : PParabolic.Space n × ℝ → ℝ,
      V (0,0) = 0 ∧
      (∀ z, z.2 ≤ b → V z = 0 ∧ U z = 0) ∧
      (∀ H : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R) h b (max H t₂ + 1) + 3
        ∀ z, z.2 ≤ H →
          V z = (if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) f (x,z.2)).toReal) z.1) ∧
          U z = (if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) (max f g) (x,z.2)).toReal) z.1)) ∧
      U (0,0) ≤ C * ∑ j ∈ I,
        (q j * (r j)^n)^(p.val.val/((n:ℝ)*(p.val.val-2)+p.val.val)) *
          (PParabolic.intrinsicTime j)^(-(n:ℝ)/((n:ℝ)*(p.val.val-2)+p.val.val)) ∧
      (C * ∑ j ∈ I,
        (q j * (r j)^n)^(p.val.val/((n:ℝ)*(p.val.val-2)+p.val.val)) *
          (PParabolic.intrinsicTime j)^(-(n:ℝ)/((n:ℝ)*(p.val.val-2)+p.val.val))) = C * ∑ j ∈ I, q j ∧
      (∀ j ∈ I, q j * (r j)^n =
        (q j)^(((n:ℝ)*(p.val.val-2)+p.val.val)/p.val.val) *
          (PParabolic.intrinsicTime j)^((n:ℝ)/p.val.val)) ∧
      max f g = (if hI : I.Nonempty then I.sup' hI (fun j => max (ψ j) (θ j)) else 0) ∧
      U (0,0) < h/4
    Summable q ∧
    Summable (fun j => q j - PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j) ∧
    C * (∑' j : ℕ, q (j+N)) < h/4 ∧
    (∀ j, N ≤ j → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < q j ∧ q j < a) ∧
    (∀ j, N ≤ j → r j ≤ a ^ ((p.val.val-2)/p.val.val) *
      (PParabolic.intrinsicTime j) ^ (1/p.val.val)) ∧
    ∃ (G O : ℕ → Set (PParabolic.Space n × ℝ)) (ψ θ : ℕ → PParabolic.Space n × ℝ → ℝ)
      (hG : ∀ j, IsCompact (G j)) (hO : ∀ j, IsCompact (O j)),
      (∀ j, N ≤ j → Site G O ψ θ hG hO j) ∧
      (∃ R : ℝ, 0 < R ∧ ∀ j, N ≤ j →
        tsupport (ψ j) ⊆ PParabolic.euclideanBall R ×ˢ Ioo (-5) 0 ∧
        tsupport (θ j) ⊆ PParabolic.euclideanBall R ×ˢ Ioo (-5) 0) ∧
      (∀ m : ℕ, N ≤ m → Outcome G O ψ θ m) ∧
      ∃ (Usrc : {m : ℕ // N ≤ m} → PParabolic.Space n × ℝ → ℝ),
        (∀ m, Usrc m (0,0) < h/4) ∧
        (∀ m, let I := Finset.Icc N m.val
          let f : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψ else 0
          let g : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI θ else 0
          ∃ R b t₁ t₂ : ℝ, R₀ < R ∧ b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < 0 ∧
            tsupport f ⊆ PParabolic.euclideanBall (3*R) ×ˢ Icc t₁ t₂ ∧
            tsupport g ⊆ PParabolic.euclideanBall (3*R) ×ˢ Icc t₁ t₂ ∧
            ∀ H : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R) h b (max H t₂+1)+3
              ∀ z, z.2 ≤ H → Usrc m z =
                (if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
                  (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) (max f g) (x,z.2)).toReal) z.1)) ∧
        ∃ (R : ℝ) (Ustep : ℕ → PParabolic.Space n × ℝ → ℝ),
          0 < R ∧
          (∀ i, N ≤ i → tsupport (ψ i) ⊆ PParabolic.euclideanBall R ×ˢ Ioo (-5) 0 ∧
            tsupport (θ i) ⊆ PParabolic.euclideanBall R ×ˢ Ioo (-5) 0) ∧
          (let χ : ℕ → PParabolic.Space n × ℝ → ℝ := fun i => max (ψ i) (θ i)
           let f : ℕ → PParabolic.Space n × ℝ → ℝ := fun j =>
             (Finset.Icc N (N+j)).sup' ⟨N,Finset.mem_Icc.mpr ⟨le_rfl,Nat.le_add_right N j⟩⟩ (fun i => χ i)
           let H : ℕ → ℝ := fun i => (i:ℝ)+1
           let L : ℕ → ℝ := fun i => PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R h (-6) (H i)+3+(i:ℝ)
           ∀ i j z, z ∈ PParabolic.euclideanBall (L i) ×ˢ Iio (H i) →
             Ustep j z = if z.2 ≤ (-6:ℝ) then 0 else
               (PParabolic.boundedBalayage p.val (PParabolic.Analysis.Comparison.continuationCylinder (L i) (-6)) (f j) h z).toReal) ∧
          (∀ U' : ℕ → PParabolic.Space n × ℝ → ℝ,
          (let χ : ℕ → PParabolic.Space n × ℝ → ℝ := fun i => max (ψ i) (θ i)
           let f : ℕ → PParabolic.Space n × ℝ → ℝ := fun j =>
             (Finset.Icc N (N+j)).sup' ⟨N,Finset.mem_Icc.mpr ⟨le_rfl,Nat.le_add_right N j⟩⟩ (fun i => χ i)
           let H : ℕ → ℝ := fun i => (i:ℝ)+1
           let L : ℕ → ℝ := fun i => PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R h (-6) (H i)+3+(i:ℝ)
           ∀ i j z, z ∈ PParabolic.euclideanBall (L i) ×ˢ Iio (H i) →
             U' j z = if z.2 ≤ (-6:ℝ) then 0 else
               (PParabolic.boundedBalayage p.val (PParabolic.Analysis.Comparison.continuationCylinder (L i) (-6)) (f j) h z).toReal) → U' = Ustep) ∧
          (∀ j z, 0 ≤ Ustep j z ∧ Ustep j z ≤ h) ∧
          (∀ j z, Ustep j z ≤ Ustep (j+1) z) ∧
          (∀ j, Ustep j (0,0) = Usrc ⟨N+j,Nat.le_add_right N j⟩ (0,0)) ∧
          let W : PParabolic.Space n × ℝ → EReal := fun z => ⨆ j : ℕ, (Ustep j z : EReal)
          let u : PParabolic.Space n × ℝ → ℝ := fun z => (W z).toReal
          PParabolic.IsSuperparabolic p.val Set.univ W ∧ (∀ z, (u z : EReal) = W z) ∧ W (0,0) ≤ (h/4 : ℝ) ∧
          W (0,0) = PParabolic.pastEssLiminf Set.univ u ⟨(0,0),Set.mem_univ _⟩ ∧
          (∀ z, PParabolic.spatialLength z.1 ≤ R₀ → -2*PParabolic.Capacity.Necessity.dyadicTime (N:ℤ) < z.2 → -6 < z.2 → z.2 < 0 → z ∉ T.theta → W z = (h:EReal)) ∧
          (∃ x : ℕ → PParabolic.Space n × ℝ, Tendsto x atTop (𝓝 (0,0)) ∧
            ∀ k, x k ∈ T.theta ∧ (x k).2 < 0 ∧ u (x k) < h/2) ∧
          (∀ z, z ∉ T.theta → PParabolic.spatialLength z.1 ≤ R₀ →
            -2 * PParabolic.Capacity.Necessity.dyadicTime (N : ℤ) < z.2 → z.2 < 0 →
            ∃ i : ℕ, N ≤ i ∧ z ∈ T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R₀} ×ˢ
              Icc (-4*PParabolic.Capacity.Necessity.dyadicTime (i:ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime (i:ℤ))) ∧
            ∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧ z ∈ V ∧
              (∀ y ∈ V, max (ψ i y) (θ i y) = h) ∧
              (∀ m, i-N ≤ m → ∀ y ∈ V, Ustep m y = h ∧ W y = (h : EReal))) ∧
          (∀ ξ ∈ frontier T.theta, ξ ∈ PParabolic.euclideanBall (R₀/2) ×ˢ
            Ioo (-2*PParabolic.Capacity.Necessity.dyadicTime (N:ℤ)) (2*PParabolic.Capacity.Necessity.dyadicTime (N:ℤ)) → ξ.2 < 0 →
            (h:EReal) ≤ Filter.liminf W (𝓝[PParabolic.Supersolutions.Internal.Comparison.negativeTimePart T.theta] ξ)) ∧
          h/2 < h ∧
          (∃ x : ℕ → PParabolic.Space n × ℝ, Tendsto x atTop (𝓝 (0,0)) ∧
            (∀ k, x k ∈ T.theta ∧ (x k).2 < 0 ∧ W (x k) < ((h/2:ℝ):EReal)) ∧
            Filter.limsup (fun k => W (x k)) atTop ≤ ((h/2:ℝ):EReal)) ∧
          ¬ PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p.val T.theta ⟨((0:PParabolic.Space n),(0:ℝ)),T.zero_mem_frontier⟩) ∧
  (∀ (p : PParabolic.Exponent) (hpc : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val < 2),
    let hrec := PParabolic.exists_capacitaryReception n hn p (Or.inl ⟨hpc,hp2⟩)
    let L := Classical.choose hrec
    let Cstar := Classical.choose (Classical.choose_spec hrec)
    ∃ C0 : ℝ, 0 < C0 ∧
    ∀ (T : PParabolic.IntrinsicData n p), T.scale = L → T.threshold = Cstar →
    ∀ (a R0 : ℝ) (ha : 0 < a), 0 < R0 →
    Summable (fun j : ℕ => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc,hp2⟩) T a ha j) →
    let ε : ℝ := 1/4
    ∃ (N : ℕ) (R b c : ℝ) (ψ : ℕ → PParabolic.Space n × ℝ → ℝ) (hbc : b < c),
      1 ≤ N ∧ R0 < R ∧ b < PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2) ∧ b < c ∧ 0 < c ∧
      IsCompact (closure T.theta ∩ {z : PParabolic.Space n × ℝ | z.2 ≤ 0}) ∧
      (closure T.theta ∩ {z : PParabolic.Space n × ℝ | z.2 ≤ 0}) ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c ∧
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
        tsupport (ψ i) ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c ∩ {y : PParabolic.Space n × ℝ | y.2 < 0} ∧
        (∀ y, 0 ≤ ψ i y ∧ ψ i y ≤ a) ∧
        ∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧
          T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
            Icc (-4*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ))) ⊆ V ∧
          ∀ y ∈ V, ψ i y = a) ∧
      (let hpStanding : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val := Or.inl ⟨hpc,hp2⟩
      let d : ℕ → ℝ := fun i => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hpStanding T a ha (i+N) + (1/2:ℝ)^(i+N)
      let K : ℝ := 2 / (PParabolic.Capacity.Necessity.regularizationAlpha p.val * PParabolic.Capacity.Necessity.regularizationGamma p.val)
      let base : ℤ := (N:ℤ)-1
      let bseq : ℕ → ℝ := fun k => PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d k
      let β : ℤ → ℝ := fun j => bseq (j-base).toNat
      let r : ℤ → ℝ := fun j => PParabolic.Capacity.Necessity.intrinsicRadius p.val (β j) j
      let θ : ℝ := (2:ℝ)^((-1:ℝ)/(2*p.val))
      let hθ0 : 0 < θ := Real.rpow_pos_of_pos (by norm_num) _
      let hθ1 : θ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
        (div_neg_of_neg_of_pos (by norm_num) (mul_pos (by norm_num) p.pos))
      let hstep := PParabolic.Boundary.Internal.Legacy.Necessity.exists_one_step_excess_estimate_with_penalized_applications n hn p hpc hp2 θ hθ0 hθ1
      let levels := PParabolic.Boundary.Necessity.intrinsicSequence n N p.val C0 (Classical.choose hstep) β r
      let Cnorm : ℝ := C0 / (((2:ℝ)^(-3/(2*p.val)))^n * (volume (PParabolic.euclideanBall (n := n) 1)).toReal)
      Summable bseq ∧ (∀ k, 0 < bseq k ∧
        PParabolic.Capacity.Necessity.regularizationAlpha p.val*bseq k ≤ bseq (k+1) ∧
        bseq (k+1) ≤ (PParabolic.Capacity.Necessity.regularizationAlpha p.val)⁻¹*bseq k) ∧
      (∀ k : ℕ, 0 < PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) (base+k)) ∧
      Tendsto (fun k : ℕ => PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) (base+k)) atTop (𝓝 0) ∧
      Antitone (fun k : ℕ => PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) (base+k)) ∧
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
        tsupport (ψ i) ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c ∩ {y : PParabolic.Space n × ℝ | y.2 < 0} ∧
        (∀ y, 0 ≤ ψ i y ∧ ψ i y ≤ a) ∧
        ∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧
          T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
            Icc (-4*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ))) ⊆ V ∧
          ∀ y ∈ V, ψ i y = a) ∧
      (∀ k, closure (PParabolic.euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) (base+k))) ×ˢ
        Icc (PParabolic.Boundary.Necessity.iterationTime (base+k-1)) (PParabolic.Boundary.Necessity.iterationTime (base+k)) ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c) ∧
      (∀ k, closure (PParabolic.euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq (k+1)) (base+(k+1)))) ×ˢ
        {PParabolic.Boundary.Necessity.iterationTime (base+k)} ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c) ∧
      (∀ (k m : ℕ), AEStronglyMeasurable (fun x =>
        (PParabolic.boundedBalayage p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
          (fun z => (Finset.Icc 0 m).sup' ⟨0,Finset.mem_Icc.mpr ⟨le_rfl,Nat.zero_le m⟩⟩
            (fun i => ψ i z)) a (x,PParabolic.Boundary.Necessity.iterationTime (base+k))).toReal)
        (volume.restrict (PParabolic.euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq (k+1)) (base+(k+1)))))) ∧
      (∀ k : ℕ, let j : ℤ := base+k
        let radius := PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq (k+1)) (base+(k+1))
        let Ulim : PParabolic.Space n × ℝ → EReal := fun z => ⨆ m : ℕ,
          (((PParabolic.boundedBalayage p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
            (fun y => (Finset.Icc 0 m).sup' ⟨0,Finset.mem_Icc.mpr ⟨le_rfl,Nat.zero_le m⟩⟩
              (fun i => ψ i y)) a z).toReal : ℝ) : EReal)
        IntegrableOn (fun x => (Ulim (x,PParabolic.Boundary.Necessity.iterationTime j)).toReal) (PParabolic.euclideanBall (n := n) radius) volume ∧
        (∫ x in PParabolic.euclideanBall (n := n) radius, (Ulim (x,PParabolic.Boundary.Necessity.iterationTime j)).toReal) /
          (volume (PParabolic.euclideanBall (n := n) radius)).toReal ≤ levels ⟨j,by omega⟩ + Cnorm*bseq k ∧
        levels ⟨j,by omega⟩ + Cnorm*bseq k < ε*a) ∧
      (∃ K : ℕ, ∀ k ≥ K,
        (∀ x ∈ PParabolic.euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq (k+1)) (base+(k+1))), PParabolic.spatialLength x < R0/2) ∧
        (-2*PParabolic.Capacity.Necessity.dyadicTime (N:ℤ) < PParabolic.Boundary.Necessity.iterationTime (base+k) ∧ PParabolic.Boundary.Necessity.iterationTime (base+k) < 0) ∧
        ∀ x ∈ PParabolic.euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq (k+1)) (base+(k+1))),
          (x,PParabolic.Boundary.Necessity.iterationTime (base+k)) ∉ T.theta →
          ∃ i : ℕ, N ≤ i ∧ (x,PParabolic.Boundary.Necessity.iterationTime (base+k)) ∈ T.thetaᶜ ∩
            ({y : PParabolic.Space n | PParabolic.spatialLength y ≤ R0} ×ˢ
              Icc (-4*PParabolic.Capacity.Necessity.dyadicTime (i:ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime (i:ℤ)))) ∧
      Monotone levels ∧ (∀ j, 0 ≤ levels j) ∧
      (∀ (k : ℕ), levels ⟨base+k,by omega⟩ < ε*a/2 ∧ Cnorm*bseq k < ε*a/2) ∧
      ∀ m : ℕ, let I := Finset.Icc 0 m
        let hI : I.Nonempty := ⟨0,Finset.mem_Icc.mpr ⟨le_rfl,Nat.zero_le m⟩⟩
        let ψmax := I.sup' hI ψ
        ∃ (P : ℕ → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b c) (u g : ℕ → PParabolic.Space n × ℝ → ℝ),
          (∀ q, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
            (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hpStanding) hbc
            0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (q+1) ψmax) (P q)) ∧
          (∀ q, ContinuousOn (u q) (PParabolic.Analysis.Comparison.continuationCylinder R b)) ∧
          (∀ q y, y ∈ PParabolic.Analysis.Comparison.continuationCylinder R b → 0 ≤ u q y ∧ u q y ≤ a) ∧
          (∀ q, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b c,
            (fun x => u q (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] (P q).interior t) ∧
          (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c →
            TendstoUniformlyOn (fun q y => u q y)
              (fun y => (PParabolic.boundedBalayage p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c) ψmax a y).toReal)
              atTop K) ∧
          (∀ q k, ∀ y ∈ PParabolic.euclideanBall (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) (base+k)) ×ˢ
            Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime (base+k)) (-2*PParabolic.Capacity.Necessity.dyadicTime (base+k)),
            g q y = ((q+1:ℕ):ℝ)*max (ψmax y-u q y) 0) ∧
          (∀ q (hb0 : b ≤ PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2)) (h0c : PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2) ≤ c),
            P q ⟨PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2),⟨hb0,h0c⟩⟩ = 0) ∧
          (∀ q k, (∫ y in PParabolic.euclideanBall (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) (base+k)) ×ˢ
            Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime (base+k)) (-2*PParabolic.Capacity.Necessity.dyadicTime (base+k)),
            g q y ∂(volume.prod volume)) ≤ C0*bseq k*(PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) (base+k))^n) ∧
          (∀ (q k : ℕ), let j : ℤ := base+k
            (∫ x in PParabolic.euclideanBall (n := n) (r (j+1)),
              max (u q (x,PParabolic.Boundary.Necessity.iterationTime j)-levels ⟨j,by omega⟩) 0) ≤ C0*bseq k*(r j)^n) ∧
          ∀ (k : ℕ), let j : ℤ := base+k
            let M : ℝ := ∫ x in PParabolic.euclideanBall (n := n) (r (j+1)),
              max ((PParabolic.boundedBalayage p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c) ψmax a
                (x,PParabolic.Boundary.Necessity.iterationTime j)).toReal-levels ⟨j,by omega⟩) 0
            M ≤ C0*bseq k*(r j)^n ∧
            M/(volume (PParabolic.euclideanBall (n := n) (r (j+1)))).toReal ≤ Cnorm*bseq k ∧
            M/(volume (PParabolic.euclideanBall (n := n) (r (j+1)))).toReal < ε*a/2) ∧
      let Q := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c
      let ψmax : ℕ → PParabolic.Space n × ℝ → ℝ := fun m z =>
        (Finset.Icc 0 m).sup' ⟨0, Finset.mem_Icc.mpr ⟨le_rfl,Nat.zero_le m⟩⟩ (fun i => ψ i z)
      let U : ℕ → PParabolic.Space n × ℝ → ℝ := fun m z => (PParabolic.boundedBalayage p Q (ψmax m) a z).toReal
      let Ulim : PParabolic.Space n × ℝ → EReal := fun z => ⨆ m : ℕ, (U m z : EReal)
      PParabolic.IsSuperparabolic p Q Ulim ∧
      (∀ z ∈ Q, (0 : EReal) ≤ Ulim z ∧ Ulim z ≤ (a : EReal)) ∧
      (∀ m z, z ∈ Q → U m z ≤ U (m+1) z) ∧
      (∀ m z, z ∈ Q → 0 ≤ U m z ∧ U m z ≤ a) ∧
      (∀ m z, z ∈ Q → (U m z : EReal) = PParabolic.boundedBalayage p Q (ψmax m) a z) ∧
      (∀ z ∈ Q, Tendsto (fun m => U m z) atTop (𝓝 (Ulim z).toReal)) ∧
      (∀ i, ∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧
        T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
          Icc (-4*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ))) ⊆ V ∧
        V ⊆ Q ∧ ∀ m, i ≤ m → ∀ z ∈ Q ∩ V, U m z = a ∧ Ulim z = (a : EReal)) ∧
      (let hpStanding : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val := Or.inl ⟨hpc,hp2⟩
       let d : ℕ → ℝ := fun i => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hpStanding T a ha (i+N) + (1/2:ℝ)^(i+N)
       let K : ℝ := 2 / (PParabolic.Capacity.Necessity.regularizationAlpha p.val * PParabolic.Capacity.Necessity.regularizationGamma p.val)
       let base : ℤ := (N:ℤ)-1
       let bseq : ℕ → ℝ := fun k => PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d k
       ∀ k : ℕ, let S := closure (PParabolic.euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) (base+k))) ×ˢ
         {PParabolic.Boundary.Necessity.iterationTime (base+k)}
         IsCompact S ∧ S ⊆ Q) ∧
      (∀ m : ℕ, ∃ v : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn v (closure (PParabolic.euclideanBall R) ×ˢ Icc b c) ∧
        (∀ x ∈ closure (PParabolic.euclideanBall R), v (x,b) = 0) ∧
        (∀ x ∈ frontier (PParabolic.euclideanBall R), ∀ t ∈ Icc b c, v (x,t) = 0) ∧
        ∀ z ∈ Q, U m z = v z) ∧
      ∃ z : ℕ → PParabolic.Space n × ℝ, (∀ k, z k ∈ T.theta ∧ z k ∈ Q ∧ (z k).2 < 0 ∧
        (Ulim (z k)).toReal < ε*a ∧ Ulim (z k) < (ε*a : EReal)) ∧
        Tendsto z atTop (𝓝 (0,0)) ∧
      (∀ x, x ∉ T.theta → PParabolic.spatialLength x.1 ≤ R0 →
        -2 * PParabolic.Capacity.Necessity.dyadicTime (N : ℤ) < x.2 → x.2 < 0 →
        ∃ W : Set (PParabolic.Space n × ℝ), IsOpen W ∧ x ∈ W ∧ W ⊆ Q ∧
          ∀ y ∈ W, Ulim y = (a : EReal)) ∧
      ∃ (ψ' : ℕ → PParabolic.Space n × ℝ → ℝ) (U' : ℕ → PParabolic.Space n × ℝ → ℝ)
        (V : PParabolic.Space n × ℝ → EReal), ψ' = ψ ∧ U' = U ∧ V = Ulim ∧
        PParabolic.IsSuperparabolic p Q V ∧
        (∀ y ∈ Q, (0 : EReal) ≤ V y ∧ V y ≤ (a : EReal)) ∧
      (∀ x, x ∉ T.theta → PParabolic.spatialLength x.1 ≤ R0 →
        -2 * PParabolic.Capacity.Necessity.dyadicTime (N : ℤ) < x.2 → x.2 < 0 →
        ∃ i : ℕ, N ≤ i ∧
          x ∈ T.thetaᶜ ∩ ({y : PParabolic.Space n | PParabolic.spatialLength y ≤ R0} ×ˢ
            Icc (-4*PParabolic.Capacity.Necessity.dyadicTime (i:ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime (i:ℤ))) ∧
          ∃ W : Set (PParabolic.Space n × ℝ), IsOpen W ∧ x ∈ W ∧ W ⊆ Q ∧
          (∀ y ∈ W, ψ (i-N) y = a) ∧
          (∀ m, i-N ≤ m → ∀ y ∈ W, U m y = a ∧ Ulim y = (a : EReal))) ∧
      (∀ ξ ∈ frontier T.theta, ξ ∈ PParabolic.euclideanBall (R0/2) ×ˢ
        Ioo (-2*PParabolic.Capacity.Necessity.dyadicTime (N:ℤ)) (2*PParabolic.Capacity.Necessity.dyadicTime (N:ℤ)) → ξ.2 < 0 →
        (a:EReal) ≤ Filter.liminf Ulim (𝓝[PParabolic.Supersolutions.Internal.Comparison.negativeTimePart T.theta] ξ)) ∧
      a/2 < a ∧
      (∃ w : ℕ → PParabolic.Space n × ℝ, Tendsto w atTop (𝓝 (0,0)) ∧
        (∀ k, w k ∈ T.theta ∧ (w k).2 < 0 ∧ Ulim (w k) < ((a/2:ℝ):EReal)) ∧
        Filter.limsup (fun k => Ulim (w k)) atTop ≤ ((a/2:ℝ):EReal)) ∧
      ¬ PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p T.theta ⟨((0:PParabolic.Space n),(0:ℝ)),T.zero_mem_frontier⟩) := by
  exact ⟨fun p => PParabolic.Boundary.Internal.Necessity.necessity_regular_perron_source hn p,
    fun p hpc hp2 => PParabolic.Boundary.Internal.Necessity.necessity_singular_perron_source hn p hpc hp2⟩
end Wiener.Necessity
end
