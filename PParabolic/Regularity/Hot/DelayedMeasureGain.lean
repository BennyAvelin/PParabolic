/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Hot.Delayed
public import PParabolic.Regularity.Harnack.Selection.Intervals
import PParabolic.Regularity.Hot.LocalExpansion
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Hot
end Wiener.LocalEnergy.Hot

public section
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace Wiener.LocalEnergy.Hot

private theorem hot_output_box_source {n : ℕ} (p : PParabolic.Exponent) (hp : 2 < p.val)
    (N ϱ δ A B Cx γ t0 T0 : ℝ) (hN : 0 < N)
    (hϱ : 0 < ϱ) (hϱ1 : ϱ ≤ 1) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hA : 0 ≤ A) (hAB : A < B) (hCx : 1 ≤ Cx) (hγ : 0 < γ) (hγ1 : γ < 1)
    (hT : 0 < T0)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (hroom : PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 8 ×ˢ
      Ioo t0 (t0+T0+B*(N^(2-p.val)*ϱ^p.val)) ⊆ U)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (hnonneg : ∀ᵐ z ∂volume.restrict U, 0 ≤ u z)
    (hexpand : ∀ (x : PParabolic.Space n) (r τ : ℝ), x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 2 →
      0 < r → r ≤ ϱ → PParabolic.Regularity.LocalEnergy.Hot.spatialBall x (Cx*r) ⊆ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 8 →
      PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u τ →
      ENNReal.ofReal δ * volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x r) < volume {y ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall x r | N < u (y,τ)} →
      Ioo (τ+A*(N^(2-p.val)*r^p.val)) (τ+B*(N^(2-p.val)*r^p.val)) ⊆
        Ioo t0 (t0+T0+B*(N^(2-p.val)*ϱ^p.val)) →
      ∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x (3*r) ×ˢ
        Ioo (τ+A*(N^(2-p.val)*r^p.val)) (τ+B*(N^(2-p.val)*r^p.val))), γ*N < u z)
    (J : ℕ) (x : Fin J → PParabolic.Space n) (r s : Fin J → ℝ)
    (hx : ∀ j, x j ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 2) (hr : ∀ j, 0 < r j ∧ r j ≤ ϱ)
    (hsp : ∀ j, PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (Cx*r j) ⊆ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 8)
    (hdensity : ∀ j,
      ENNReal.ofReal δ * volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (r j) ×ˢ
        Ioo (s j-N^(2-p.val)*(r j)^p.val) (s j+N^(2-p.val)*(r j)^p.val)) <
      volume ((PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (r j) ×ˢ
        Ioo (s j-N^(2-p.val)*(r j)^p.val) (s j+N^(2-p.val)*(r j)^p.val)) ∩
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 2 ×ˢ Ioo t0 (t0+T0)) ∩ {z | N < u z})) :
    ∃ τ : Fin J → ℝ,
      (∀ j, τ j ∈
        Ioo (s j-N^(2-p.val)*(r j)^p.val) (s j+N^(2-p.val)*(r j)^p.val) ∩
          Ioo t0 (t0+T0) ∧ PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u (τ j) ∧
        ENNReal.ofReal δ * volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (r j)) <
          volume {y ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (r j) | N < u (y,τ j)}) ∧
    ∀ j,
      let I := Ioo (τ j+A*(N^(2-p.val)*(r j)^p.val)) (τ j+B*(N^(2-p.val)*(r j)^p.val))
      I ⊆ Ioo t0 (t0+T0+B*(N^(2-p.val)*ϱ^p.val)) ∧
      (∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (3*r j) ×ˢ I), γ*N < u z) ∧
      volume (((PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (3*r j) ∩ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 2) ×ˢ I) \
        ((PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 2 ×ˢ Ioo t0 (t0+T0+B*(N^(2-p.val)*ϱ^p.val))) ∩ {z | γ*N < u z})) = 0 := by
  exact PParabolic.Regularity.Internal.LocalEnergy.Hot.hot_output_boxes p hp N ϱ δ A B Cx γ t0 T0 hN hϱ hϱ1 hδ hδ1
    hA hAB hCx hγ hγ1 hT U hU hroom u G hu hnonneg hexpand J x r s hx hr hsp hdensity

private theorem hot_section_charge_source {n : ℕ} (p : PParabolic.Exponent) (hp : 2 < p.val)
    (N ϱ δ A B Cx γ t0 T0 : ℝ) (hN : 0 < N)
    (hϱ : 0 < ϱ) (hϱ1 : ϱ ≤ 1) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hA : 0 ≤ A) (hAB : A < B) (hCx : 1 ≤ Cx) (hγ : 0 < γ) (hγ1 : γ < 1)
    (hT : 0 < T0)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (hroom : PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 8 ×ˢ
      Ioo t0 (t0+T0+B*(N^(2-p.val)*ϱ^p.val)) ⊆ U)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (hnonneg : ∀ᵐ z ∂volume.restrict U, 0 ≤ u z)
    (hexpand : ∀ (x : PParabolic.Space n) (r τ : ℝ), x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 2 →
      0 < r → r ≤ ϱ → PParabolic.Regularity.LocalEnergy.Hot.spatialBall x (Cx*r) ⊆ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 8 →
      PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u τ →
      ENNReal.ofReal δ * volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x r) < volume {y ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall x r | N < u (y,τ)} →
      Ioo (τ+A*(N^(2-p.val)*r^p.val)) (τ+B*(N^(2-p.val)*r^p.val)) ⊆
        Ioo t0 (t0+T0+B*(N^(2-p.val)*ϱ^p.val)) →
      ∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x (3*r) ×ˢ
        Ioo (τ+A*(N^(2-p.val)*r^p.val)) (τ+B*(N^(2-p.val)*r^p.val))), γ*N < u z)
    (J : ℕ) (x : Fin J → PParabolic.Space n) (r s : Fin J → ℝ)
    (hx : ∀ j, x j ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 2) (hr : ∀ j, 0 < r j ∧ r j ≤ ϱ)
    (hsp : ∀ j, PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (Cx*r j) ⊆ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 8)
    (hdensity : ∀ j,
      ENNReal.ofReal δ * volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (r j) ×ˢ
        Ioo (s j-N^(2-p.val)*(r j)^p.val) (s j+N^(2-p.val)*(r j)^p.val)) <
      volume ((PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (r j) ×ˢ
        Ioo (s j-N^(2-p.val)*(r j)^p.val) (s j+N^(2-p.val)*(r j)^p.val)) ∩
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 2 ×ˢ Ioo t0 (t0+T0)) ∩ {z | N < u z})) :
    ∃ τ : Fin J → ℝ,
      (∀ j, τ j ∈
        Ioo (s j-N^(2-p.val)*(r j)^p.val) (s j+N^(2-p.val)*(r j)^p.val) ∩
          Ioo t0 (t0+T0) ∧ PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u (τ j) ∧
        ENNReal.ofReal δ*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (r j)) <
          volume {y ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (r j) | N < u (y,τ j)}) ∧
      let c := (B-A)/(2*B+4)
      let top := t0+T0+B*(N^(2-p.val)*ϱ^p.val)
      let I := fun j => Ioo (s j-N^(2-p.val)*(r j)^p.val) (s j+N^(2-p.val)*(r j)^p.val)
      let O := fun j => Ioo (τ j+A*(N^(2-p.val)*(r j)^p.val)) (τ j+B*(N^(2-p.val)*(r j)^p.val))
      let P := fun j => PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (r j) ×ˢ I j
      (∀ j, O j ⊆ Ioo t0 top ∧
        ∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (3*r j) ×ˢ O j), γ*N < u z) ∧
      (∀ᵐ y ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2),
        volume (⋃ j, ⋃ (_ : y ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (r j)), O j) ≤
          volume {t ∈ Ioo t0 top | γ*N < u (y,t)} ∧
        ENNReal.ofReal c*volume (⋃ j, ⋃ (_ : y ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (r j)), I j) ≤
          volume (⋃ j, ⋃ (_ : y ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (r j)), O j)) ∧
      ENNReal.ofReal c*volume ((⋃ j, P j) ∩ (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 ×ˢ Set.univ)) ≤
        volume ((PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 ×ˢ Ioo t0 top) ∩ {z | γ*N < u z}) := by
  have hGeometry :
      ∀ (K : ℕ) (C D : ℝ) (hC : 0 ≤ C) (hCD : C < D)
        (a b τ : Fin K → ℝ) (hτ : ∀ j, τ j ∈ Ioo (a j) (b j)),
        let q := fun j => (b j-a j)/2
        let I := fun j => Ioo (a j) (b j)
        let O := fun j => Ioo (τ j+C*q j) (τ j+D*q j)
        ∃ m : ℕ, ∃ α β : Fin m → ℝ, ∃ assignment : Fin K → Fin m,
          (∀ ν, α ν < β ν) ∧
          Pairwise (fun ν μ => Disjoint (Ioo (α ν) (β ν)) (Ioo (α μ) (β μ))) ∧
          (⋃ j, O j) = ⋃ ν, Ioo (α ν) (β ν) ∧
          (∀ j, O j ⊆ Ioo (α (assignment j)) (β (assignment j))) ∧
          (∀ j, (D-C)*q j ≤ β (assignment j)-α (assignment j)) ∧
          (∀ j, I j ⊆ Ioo
            (α (assignment j)-(C+2)*(β (assignment j)-α (assignment j))/(D-C))
            (β (assignment j)+2*(β (assignment j)-α (assignment j))/(D-C))) ∧
          volume (⋃ j, I j) ≤ ENNReal.ofReal ((D+4)/(D-C)) * volume (⋃ j, O j) ∧
          ENNReal.ofReal ((D-C)/(D+4)) * volume (⋃ j, I j) ≤ volume (⋃ j, O j) ∧
          0 < (D-C)/(2*D+4) ∧
          ENNReal.ofReal ((D-C)/(2*D+4)) * volume (⋃ j, I j) ≤ volume (⋃ j, O j) := by
    intro K C D hC hCD a b τ hτ
    exact PParabolic.Regularity.Internal.Selection.Hot.delayed_interval_components K C D hC hCD a b τ hτ
  obtain ⟨τ, hτ, hout⟩ := PParabolic.Regularity.Internal.LocalEnergy.Hot.hot_output_boxes p hp N ϱ δ A B Cx γ t0 T0 hN
    hϱ hϱ1 hδ hδ1 hA hAB hCx hγ hγ1 hT U hU hroom u G hu hnonneg
    hexpand J x r s hx hr hsp hdensity
  let q : Fin J → ℝ := fun j => N^(2-p.val)*(r j)^p.val
  let I : Fin J → Set ℝ := fun j => Ioo (s j-q j) (s j+q j)
  let O : Fin J → Set ℝ := fun j => Ioo (τ j+A*q j) (τ j+B*q j)
  let P : Fin J → Set (PParabolic.Space n × ℝ) := fun j => PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (r j) ×ˢ I j
  let c : ℝ := (B-A)/(2*B+4)
  let top : ℝ := t0+T0+B*(N^(2-p.val)*ϱ^p.val)
  have hB : 0 < B := lt_of_le_of_lt hA hAB
  have hc : 0 < c := by
    dsimp [c]
    positivity
  have hB2meas : MeasurableSet (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2) :=
    (PParabolic.Regularity.Internal.LocalEnergy.Hot.isOpen_spatialBall (0 : PParabolic.Space n) 2).measurableSet
  have hbox (j : Fin J) : O j ⊆ Ioo t0 top ∧
      (∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (3*r j) ×ˢ O j), γ*N < u z) := by
    simpa only [O, top] using ⟨(hout j).1, (hout j).2.1⟩
  have hpoint : ∀ y : PParabolic.Space n,
      ENNReal.ofReal c * volume (⋃ j, ⋃ (_ : y ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (r j)), I j) ≤
        volume (⋃ j, ⋃ (_ : y ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (r j)), O j) := by
    intro y
    classical
    by_cases hActive : ∃ j, y ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (r j)
    · let j0 : Fin J := Classical.choose hActive
      have hj0 : y ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j0) (r j0) := Classical.choose_spec hActive
      let a : Fin J → ℝ := fun j =>
        if y ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (r j) then s j-q j else s j0-q j0
      let b : Fin J → ℝ := fun j =>
        if y ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (r j) then s j+q j else s j0+q j0
      let τ' : Fin J → ℝ := fun j =>
        if y ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (r j) then τ j else τ j0
      have hτ' : ∀ j, τ' j ∈ Ioo (a j) (b j) := by
        intro j
        by_cases hj : y ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (r j)
        · simpa [τ', a, b, q, I, hj] using (hτ j).1.1
        · simpa [τ', a, b, q, I, hj] using (hτ j0).1.1
      have hgeom := hGeometry J A B hA hAB a b τ' hτ'
      rcases hgeom with ⟨m, α, β, assignment, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
      have hq' (j : Fin J) : (b j-a j)/2 =
          if y ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (r j) then q j else q j0 := by
        by_cases hj : y ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (r j)
        · simp [a, b, q, hj]
        · simp [a, b, q, hj]
      have hIunion : (⋃ j, Ioo (a j) (b j)) =
          ⋃ j, ⋃ (_ : y ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (r j)), I j := by
        ext t
        constructor
        · intro ht
          rcases mem_iUnion.mp ht with ⟨j, htj⟩
          by_cases hj : y ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (r j)
          · exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hj, by simpa [a, b, I, q, hj] using htj⟩⟩
          · exact mem_iUnion.mpr ⟨j0, mem_iUnion.mpr ⟨hj0, by simpa [a, b, I, q, hj] using htj⟩⟩
        · intro ht
          rcases mem_iUnion.mp ht with ⟨j, htj⟩
          rcases mem_iUnion.mp htj with ⟨hj, htj⟩
          exact mem_iUnion.mpr ⟨j, by simpa [a, b, I, q, hj] using htj⟩
      have hOunion : (⋃ j, Ioo (τ' j+A*((b j-a j)/2)) (τ' j+B*((b j-a j)/2))) =
          ⋃ j, ⋃ (_ : y ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (r j)), O j := by
        ext t
        constructor
        · intro ht
          rcases mem_iUnion.mp ht with ⟨j, htj⟩
          by_cases hj : y ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (r j)
          · exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hj, by simpa [τ', O, q, hq' j, hj] using htj⟩⟩
          · exact mem_iUnion.mpr ⟨j0, mem_iUnion.mpr ⟨hj0, by simpa [τ', O, q, hq', hj] using htj⟩⟩
        · intro ht
          rcases mem_iUnion.mp ht with ⟨j, htj⟩
          rcases mem_iUnion.mp htj with ⟨hj, htj⟩
          exact mem_iUnion.mpr ⟨j, by simpa [τ', O, q, hq' j, hj] using htj⟩
      rw [hIunion, hOunion] at h10
      simpa [c] using h10
    · have hIempty : (⋃ j, ⋃ (_ : y ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (r j)), I j) = ∅ := by
        ext t
        constructor
        · intro ht
          rcases mem_iUnion.mp ht with ⟨j, htj⟩
          rcases mem_iUnion.mp htj with ⟨hj, _⟩
          exact (hActive ⟨j, hj⟩).elim
        · simp
      have hOempty : (⋃ j, ⋃ (_ : y ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (r j)), O j) = ∅ := by
        ext t
        constructor
        · intro ht
          rcases mem_iUnion.mp ht with ⟨j, htj⟩
          rcases mem_iUnion.mp htj with ⟨hj, _⟩
          exact (hActive ⟨j, hj⟩).elim
        · simp
      simp [hIempty, hOempty]
  refine ⟨τ, ?_⟩
  dsimp only [c, top, I, O, P]
  refine ⟨hτ, ?_, ?_, ?_⟩
  · intro j
    exact hbox j
  · let X : Fin J → Set (PParabolic.Space n × ℝ) := fun j =>
      (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (r j) ∩ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2) ×ˢ O j
    let V : Set (PParabolic.Space n × ℝ) := ⋃ j, X j
    let L : Set (PParabolic.Space n × ℝ) :=
      (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 ×ˢ Ioo t0 top) ∩ {z | γ*N < u z}
    have hboxNull (j : Fin J) :
        volume (((PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (3*r j) ∩ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2) ×ˢ O j) \ L) = 0 := by
      simpa only [O, top, L] using (hout j).2.2
    have hsmallNull (j : Fin J) : volume (X j \ L) = 0 := by
      apply measure_mono_null ?_ (hboxNull j)
      rintro z ⟨⟨⟨hxj, hy⟩, ht⟩, hzL⟩
      refine ⟨⟨⟨PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_mono (x j) (by nlinarith [(hr j).1] : r j ≤ 3*r j) hxj, hy⟩, ht⟩, hzL⟩
    have hVbad : volume (V \ L) = 0 := by
      apply le_antisymm
      · calc
          volume (V \ L) ≤ volume (⋃ j, X j \ L) := by
            apply measure_mono
            rintro z ⟨hzV, hzL⟩
            rcases mem_iUnion.mp hzV with ⟨j, hzj⟩
            exact mem_iUnion.mpr ⟨j, ⟨hzj, hzL⟩⟩
          _ ≤ ∑ j, volume (X j \ L) := measure_iUnion_fintype_le volume _
          _ = 0 := by simp [hsmallNull]
      · exact bot_le
    have hVae : V ≤ᵐ[volume] L := ae_le_set.2 hVbad
    have hVprod : V ≤ᵐ[(volume : Measure (PParabolic.Space n)).prod (volume : Measure ℝ)] L := by
      simpa only [Measure.volume_eq_prod] using hVae
    have hVsections := Measure.ae_ae_of_ae_prod hVprod
    have hVsectionsB : ∀ᵐ y ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2),
        ∀ᵐ t ∂volume, (y,t) ∈ V → (y,t) ∈ L := ae_restrict_of_ae hVsections
    filter_upwards [hVsectionsB, ae_restrict_mem hB2meas] with y hyV hyB
    have hfiber : {t : ℝ | (y,t) ∈ V} ≤ᵐ[volume] {t | (y,t) ∈ L} := by
      filter_upwards [hyV] with t ht
      exact ht
    have hVfiber : {t : ℝ | (y,t) ∈ V} =
        ⋃ j, ⋃ (_ : y ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (r j)), O j := by
      ext t
      simp [V, X, hyB]
    have hLfiber : {t : ℝ | (y,t) ∈ L} = {t ∈ Ioo t0 top | γ*N < u (y,t)} := by
      ext t
      simp [L, hyB]
    rw [hVfiber, hLfiber] at hfiber
    exact ⟨measure_mono_ae hfiber, hpoint y⟩
  · let W : Set (PParabolic.Space n × ℝ) :=
      (⋃ j, PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (r j) ×ˢ I j) ∩
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 ×ˢ Set.univ)
    let X : Fin J → Set (PParabolic.Space n × ℝ) := fun j =>
      (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (r j) ∩ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2) ×ˢ I j
    let V : Set (PParabolic.Space n × ℝ) := ⋃ j, (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (r j) ∩ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2) ×ˢ O j
    let L : Set (PParabolic.Space n × ℝ) :=
      (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 ×ˢ Ioo t0 top) ∩ {z | γ*N < u z}
    have hboxNull (j : Fin J) :
        volume (((PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (3*r j) ∩ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2) ×ˢ O j) \ L) = 0 := by
      simpa only [O, top, L] using (hout j).2.2
    have hsmallNull (j : Fin J) :
        volume (((PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (r j) ∩ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2) ×ˢ O j) \ L) = 0 := by
      apply measure_mono_null ?_ (hboxNull j)
      rintro z ⟨⟨⟨hxj, hy⟩, ht⟩, hzL⟩
      exact ⟨⟨⟨PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_mono (x j)
        (by nlinarith [(hr j).1] : r j ≤ 3*r j) hxj, hy⟩, ht⟩, hzL⟩
    have hVbad : volume (V \ L) = 0 := by
      apply le_antisymm
      · calc
          volume (V \ L) ≤ volume (⋃ j,
              ((PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (r j) ∩ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2) ×ˢ O j) \ L) := by
            apply measure_mono
            rintro z ⟨hzV, hzL⟩
            rcases mem_iUnion.mp hzV with ⟨j, hzj⟩
            exact mem_iUnion.mpr ⟨j, ⟨hzj, hzL⟩⟩
          _ ≤ ∑ j, volume (((PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (r j) ∩ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2) ×ˢ O j) \ L) :=
            measure_iUnion_fintype_le volume _
          _ = 0 := by simp [hsmallNull]
      · exact bot_le
    have hVae : V ≤ᵐ[volume] L := ae_le_set.2 hVbad
    have hWmeas : MeasurableSet W := by
      dsimp only [W, I]
      exact (MeasurableSet.iUnion fun j =>
          (PParabolic.Regularity.Internal.LocalEnergy.Hot.isOpen_spatialBall (x j) (r j)).measurableSet.prod measurableSet_Ioo).inter
        (hB2meas.prod MeasurableSet.univ)
    have hVmeas : MeasurableSet V := by
      dsimp only [V, O]
      exact MeasurableSet.iUnion fun j =>
        ((PParabolic.Regularity.Internal.LocalEnergy.Hot.isOpen_spatialBall (x j) (r j)).measurableSet.inter hB2meas).prod measurableSet_Ioo
    have hWfubini : volume W = ∫⁻ y, volume {t | (y,t) ∈ W} ∂volume := by
      rw [Measure.volume_eq_prod]
      exact Measure.prod_apply hWmeas
    have hVfubini : volume V = ∫⁻ y, volume {t | (y,t) ∈ V} ∂volume := by
      rw [Measure.volume_eq_prod]
      exact Measure.prod_apply hVmeas
    have hpointGlobal : ∀ᵐ y ∂volume,
        ENNReal.ofReal c * volume {t | (y,t) ∈ W} ≤ volume {t | (y,t) ∈ V} := by
      filter_upwards [] with y
      by_cases hy : y ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2
      · have hWfiber : {t | (y,t) ∈ W} =
            ⋃ j, ⋃ (_ : y ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (r j)), I j := by
          ext t
          simp [W, hy]
        have hVfiber : {t | (y,t) ∈ V} =
            ⋃ j, ⋃ (_ : y ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (r j)), O j := by
          ext t
          simp [V, hy]
        rw [hWfiber, hVfiber]
        exact hpoint y
      · simp [W, V, hy]
    have htotal : ENNReal.ofReal c * volume W ≤ volume L := by
      calc
        ENNReal.ofReal c * volume W =
            ∫⁻ y, ENNReal.ofReal c * volume {t | (y,t) ∈ W} ∂volume := by
          rw [hWfubini, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ ∫⁻ y, volume {t | (y,t) ∈ V} ∂volume := lintegral_mono_ae hpointGlobal
        _ = volume V := hVfubini.symm
        _ ≤ volume L := measure_mono_ae hVae
    exact htotal


theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Hot.hot_delayed_measure_gain_source {n : ℕ} (p : PParabolic.Exponent) (hp : 2 < p.val)
    (N ϱ δ A B Cx γ t0 T0 : ℝ) (hN : 0 < N)
    (hϱ : 0 < ϱ) (hϱ1 : ϱ ≤ 1) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hA : 0 ≤ A) (hAB : A < B) (hCx : 1 ≤ Cx) (hγ : 0 < γ) (hγ1 : γ < 1)
    (hT : 0 < T0)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (hroom : PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 8 ×ˢ
      Ioo t0 (t0+T0+B*(N^(2-p.val)*ϱ^p.val)) ⊆ U)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (hnonneg : ∀ᵐ z ∂volume.restrict U, 0 ≤ u z)
    (hexpand : ∀ (x : PParabolic.Space n) (r τ : ℝ), x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 2 →
      0 < r → r ≤ ϱ → PParabolic.Regularity.LocalEnergy.Hot.spatialBall x (Cx*r) ⊆ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 8 →
      PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u τ →
      ENNReal.ofReal δ * volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x r) < volume {y ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall x r | N < u (y,τ)} →
      Ioo (τ+A*(N^(2-p.val)*r^p.val)) (τ+B*(N^(2-p.val)*r^p.val)) ⊆
        Ioo t0 (t0+T0+B*(N^(2-p.val)*ϱ^p.val)) →
      ∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x (3*r) ×ˢ
        Ioo (τ+A*(N^(2-p.val)*r^p.val)) (τ+B*(N^(2-p.val)*r^p.val))), γ*N < u z)
    (D : Set (PParabolic.Space n × ℝ)) (hD : MeasurableSet D)
    (hDQ : D ⊆ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 2 ×ˢ Ioo t0 (t0+T0))
    (hcover : ∀ ε : ℝ, 0 < ε → ∃ (J : ℕ) (x : Fin J → PParabolic.Space n) (r s : Fin J → ℝ),
      (∀ j, x j ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 2) ∧
      (∀ j, 0 < r j ∧ r j ≤ ϱ) ∧
      (∀ j, PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (Cx*r j) ⊆ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 8) ∧
      (∀ j, ENNReal.ofReal δ*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (r j) ×ˢ
        Ioo (s j-N^(2-p.val)*(r j)^p.val) (s j+N^(2-p.val)*(r j)^p.val)) <
        volume ((PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (r j) ×ˢ
        Ioo (s j-N^(2-p.val)*(r j)^p.val) (s j+N^(2-p.val)*(r j)^p.val)) ∩
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 2 ×ˢ Ioo t0 (t0+T0)) ∩ {z | N < u z})) ∧
      volume (D \ (⋃ j, (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (r j) ×ˢ
        Ioo (s j-N^(2-p.val)*(r j)^p.val) (s j+N^(2-p.val)*(r j)^p.val)) ∩
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 2 ×ˢ Ioo t0 (t0+T0)))) < ENNReal.ofReal ε) :
    let Q1 := PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 ×ˢ Ioo t0 (t0+T0+B*(N^(2-p.val)*ϱ^p.val))
    let E := (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 ×ˢ Ioo t0 (t0+T0)) ∩ {z | N < u z}
    let c := (B-A)/(2*B+4)
    (∀ ε : ℝ, 0 < ε → ENNReal.ofReal c*(volume D-ENNReal.ofReal ε) ≤
      volume (Q1 ∩ {z | γ*N < u z})) ∧
    ENNReal.ofReal c*volume D ≤ volume (Q1 ∩ {z | γ*N < u z}) ∧
    (ENNReal.ofReal (2/c)*volume E ≤ volume D →
      2*volume E ≤ volume (Q1 ∩ {z | γ*N < u z})) := by
  dsimp only
  let c : ℝ := (B-A)/(2*B+4)
  let top : ℝ := t0+T0+B*(N^(2-p.val)*ϱ^p.val)
  let E : Set (PParabolic.Space n × ℝ) :=
    (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 ×ˢ Ioo t0 (t0+T0)) ∩ {z | N < u z}
  have hB : 0 < B := lt_of_le_of_lt hA hAB
  have hc : 0 < c := by
    dsimp [c]
    exact div_pos (by linarith) (by linarith)
  have hQ1bounded : Bornology.IsBounded (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 ×ˢ Ioo t0 top) := by
    rw [PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq]
    exact (PParabolic.Analysis.isBounded_euclideanBall 2).prod (Metric.isBounded_Ioo t0 top)
  have houtputFinite :
      volume ((PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 ×ˢ Ioo t0 top) ∩ {z | γ*N < u z}) < ⊤ := by
    exact (measure_mono inter_subset_left).trans_lt hQ1bounded.measure_lt_top
  have _hDmeas : MeasurableSet D := hD
  have hfirst : ∀ ε : ℝ, 0 < ε →
      ENNReal.ofReal c * (volume D-ENNReal.ofReal ε) ≤
        volume ((PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 ×ˢ Ioo t0 top) ∩ {z | γ*N < u z}) := by
    intro ε hε
    obtain ⟨J, x, r, s, hx, hr, hsp, hdensity, hres⟩ := hcover ε hε
    obtain ⟨τ, hτ, hboxes, hslices, hcharge⟩ :=
      Wiener.LocalEnergy.Hot.hot_section_charge_source p hp N ϱ δ A B Cx γ t0 T0 hN hϱ hϱ1
        hδ hδ1 hA hAB hCx hγ hγ1 hT U hU hroom u G hu hnonneg hexpand
        J x r s hx hr hsp hdensity
    let C : Set (PParabolic.Space n × ℝ) :=
      ⋃ j, (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (r j) ×ˢ
        Ioo (s j-N^(2-p.val)*(r j)^p.val) (s j+N^(2-p.val)*(r j)^p.val)) ∩
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 ×ˢ Ioo t0 (t0+T0))
    let W : Set (PParabolic.Space n × ℝ) :=
      (⋃ j, PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (r j) ×ˢ
        Ioo (s j-N^(2-p.val)*(r j)^p.val) (s j+N^(2-p.val)*(r j)^p.val)) ∩
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 ×ˢ Set.univ)
    have hrem : D \ W ⊆ D \ C := by
      intro z hz
      refine ⟨hz.1, ?_⟩
      intro hzC
      rcases mem_iUnion.mp hzC with ⟨j, hj⟩
      have hzDbox := hDQ hz.1
      have hzW : z ∈ W :=
        ⟨mem_iUnion.mpr ⟨j, hj.1⟩, ⟨hzDbox.1, Set.mem_univ _⟩⟩
      exact hz.2 hzW
    have hremMeasure : volume (D \ W) < ENNReal.ofReal ε := by
      calc
        volume (D \ W) ≤ volume (D \ C) := measure_mono hrem
        _ < ENNReal.ofReal ε := by simpa only [C] using hres
    have hDle : volume D ≤ volume W + ENNReal.ofReal ε := by
      have hcoverD : D ⊆ W ∪ (D \ W) := by
        intro z hz
        by_cases hzW : z ∈ W
        · exact Or.inl hzW
        · exact Or.inr ⟨hz, hzW⟩
      calc
        volume D ≤ volume (W ∪ (D \ W)) := measure_mono hcoverD
        _ ≤ volume W + volume (D \ W) := measure_union_le _ _
        _ ≤ volume W + ENNReal.ofReal ε := add_le_add le_rfl hremMeasure.le
    have hDsubW : volume D-ENNReal.ofReal ε ≤ volume W :=
      tsub_le_iff_right.mpr hDle
    have hchargeW : ENNReal.ofReal c * volume W ≤
        volume ((PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 ×ˢ Ioo t0 top) ∩ {z | γ*N < u z}) := by
      simpa only [c, W] using hcharge
    calc
      ENNReal.ofReal c * (volume D-ENNReal.ofReal ε) ≤ ENNReal.ofReal c * volume W :=
        mul_le_mul_right hDsubW (ENNReal.ofReal c)
      _ ≤ volume ((PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 ×ˢ Ioo t0 top) ∩ {z | γ*N < u z}) := hchargeW
  have hmain : ENNReal.ofReal c * volume D ≤
      volume ((PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 ×ˢ Ioo t0 top) ∩ {z | γ*N < u z}) := by
    apply ENNReal.le_of_forall_pos_le_add
    intro η hη hfin
    let ε : ℝ := η.toReal/(c+1)
    have hε : 0 < ε := by
      dsimp [ε]
      positivity
    have hεfirst := hfirst ε hε
    have herr : ENNReal.ofReal c * ENNReal.ofReal ε ≤ η := by
      have hreal : c*ε ≤ η.toReal := by
        dsimp [ε]
        have hcpos : 0 < c := hc
        have hηreal : 0 ≤ η.toReal := by positivity
        have hηmul : c*η.toReal ≤ η.toReal*(c+1) := by nlinarith
        rw [← mul_div_assoc]
        exact (div_le_iff₀ (by linarith : 0 < c+1)).2 hηmul
      calc
        ENNReal.ofReal c * ENNReal.ofReal ε = ENNReal.ofReal (c*ε) := by
          rw [ENNReal.ofReal_mul (by positivity : 0 ≤ c)]
        _ ≤ ENNReal.ofReal η.toReal := ENNReal.ofReal_le_ofReal hreal
        _ = (η : ENNReal) := ENNReal.ofReal_toReal ENNReal.coe_ne_top
    have hsplit : ENNReal.ofReal c * volume D ≤
        ENNReal.ofReal c * (volume D-ENNReal.ofReal ε) +
          ENNReal.ofReal c * ENNReal.ofReal ε := by
      calc
        ENNReal.ofReal c * volume D ≤
            ENNReal.ofReal c * ((volume D-ENNReal.ofReal ε)+ENNReal.ofReal ε) :=
          mul_le_mul_right le_tsub_add (ENNReal.ofReal c)
        _ = ENNReal.ofReal c * (volume D-ENNReal.ofReal ε) +
              ENNReal.ofReal c * ENNReal.ofReal ε := by rw [mul_add]
    calc
      ENNReal.ofReal c * volume D ≤
          ENNReal.ofReal c * (volume D-ENNReal.ofReal ε) +
            ENNReal.ofReal c * ENNReal.ofReal ε := hsplit
      _ ≤ volume ((PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 ×ˢ Ioo t0 top) ∩ {z | γ*N < u z}) + η :=
        add_le_add hεfirst herr
  refine ⟨hfirst, hmain, ?_⟩
  intro hE
  have hcFactor : ENNReal.ofReal c * ENNReal.ofReal (2/c) = 2 := by
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ c)]
    have hmul : c*(2/c) = 2 := by field_simp
    rw [hmul]
    norm_num
  calc
    2*volume E =
        (ENNReal.ofReal c * ENNReal.ofReal (2/c))*volume E := by rw [hcFactor]
    _ = ENNReal.ofReal c * (ENNReal.ofReal (2/c)*volume E) := by ac_rfl
    _ ≤ ENNReal.ofReal c * volume D := mul_le_mul_right hE (ENNReal.ofReal c)
    _ ≤ volume ((PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 ×ˢ Ioo t0 top) ∩ {z | γ*N < u z}) := hmain


end Wiener.LocalEnergy.Hot
