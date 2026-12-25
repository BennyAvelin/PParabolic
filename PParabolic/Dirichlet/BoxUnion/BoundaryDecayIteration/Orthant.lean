/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.Cubes
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
namespace Wiener.Resolutivity.Dirichlet
open Set MeasureTheory Wiener
open scoped ENNReal
open Classical

/-- The intersection of the source cube with the chosen open orthant. -/
@[expose] noncomputable def _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.orthantBox {n : ℕ} (x : PParabolic.Space n) (r : ℝ) (s : Fin n → ℝ) : Set (PParabolic.Space n) :=
  Set.univ.pi (fun i => if s i = -1 then Ioo (x i-r) (x i) else Ioo (x i) (x i+r))

private theorem volume_orthantBox {n : ℕ} (x : PParabolic.Space n) {r : ℝ} (hr : 0 < r)
    (s : Fin n → ℝ) : volume (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.orthantBox x r s) = ENNReal.ofReal (r^n) := by
  rw [PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.orthantBox, volume_pi_pi]
  have hwidth (i : Fin n) : volume (if s i = -1 then Ioo (x i-r) (x i)
      else Ioo (x i) (x i+r)) = ENNReal.ofReal r := by
    split_ifs <;> simp [Real.volume_Ioo, show x i-(x i-r)=r by ring,
      show (x i+r)-x i=r by ring]
  simp only [hwidth, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (ENNReal.ofReal_pow hr.le n).symm

private theorem dd34_orthantBox_subset_cube {n : ℕ} (x : PParabolic.Space n) {r : ℝ}
    (s : Fin n → ℝ) (_hs : ∀ i, s i = -1 ∨ s i = 1) :
    PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.orthantBox x r s ⊆ PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r := by
  intro y hy
  apply (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube_iff x y r).2
  intro i
  have hi : y i ∈ (if s i = -1 then Ioo (x i-r) (x i) else Ioo (x i) (x i+r)) := hy i (mem_univ i)
  split_ifs at hi <;> rw [abs_lt] <;> constructor <;> linarith [hi.1,hi.2]

theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_exterior_orthant_measure {n : ℕ} (x : PParabolic.Space n) {r : ℝ} (hr : 0 < r)
    (rstar : ℝ) (hrstar : r < rstar) (s : Fin n → ℝ)
    (hs : ∀ i, s i = -1 ∨ s i = 1) :
    (volume (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r ∩ {y : PParabolic.Space n |
      ∀ i, 0 < s i*(y i-x i) ∧ s i*(y i-x i) < rstar})).toReal =
      (1/2:ℝ)^n * (volume (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r)).toReal := by
  have heq : PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r ∩ {y : PParabolic.Space n |
      ∀ i, 0 < s i*(y i-x i) ∧ s i*(y i-x i) < rstar} = PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.orthantBox x r s := by
    ext y
    constructor
    · rintro ⟨hy,hdir⟩
      change ∀ i, i ∈ univ → y i ∈ (if s i = -1 then Ioo (x i-r) (x i) else Ioo (x i) (x i+r))
      intro i _
      have hcoord := (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube_iff x y r).1 hy i
      rw [abs_lt] at hcoord
      have hd := hdir i
      rcases hs i with hsi | hsi
      · simp only [hsi, if_true]
        rw [hsi] at hd
        exact ⟨by linarith [hcoord.1],by linarith [hd.1]⟩
      · simp only [hsi, show (1:ℝ) ≠ -1 by norm_num, if_false]
        rw [hsi] at hd
        exact ⟨by linarith [hd.1],by linarith [hcoord.2]⟩
    · intro hy
      refine ⟨Wiener.Resolutivity.Dirichlet.dd34_orthantBox_subset_cube x s hs hy, ?_⟩
      intro i
      have hi : y i ∈ (if s i = -1 then Ioo (x i-r) (x i) else Ioo (x i) (x i+r)) := hy i (mem_univ i)
      rcases hs i with hsi | hsi
      · simp only [hsi, if_true] at hi
        rw [hsi]
        constructor <;> linarith [hi.1,hi.2]
      · simp only [hsi, show (1:ℝ) ≠ -1 by norm_num, if_false] at hi
        rw [hsi]
        constructor <;> linarith [hi.1,hi.2]
  rw [heq, Wiener.Resolutivity.Dirichlet.volume_orthantBox x hr s, PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.volume_cube x hr,
    ENNReal.toReal_ofReal (pow_nonneg hr.le _),
    ENNReal.toReal_ofReal (pow_nonneg (by positivity : 0 ≤ 2*r) _), ← mul_pow]
  congr 1
  ring

theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_orthant_positive_donor {n : ℕ} (x : PParabolic.Space n) {r : ℝ} (hr : 0 < r)
    (s : Fin n → ℝ) (hs : ∀ i, s i = -1 ∨ s i = 1)
    (D : Set (PParabolic.Space n)) (rstar : ℝ) (hrstar : r < rstar)
    (horth : ∀ y : PParabolic.Space n,
      (∀ i, 0 < s i*(y i-x i) ∧ s i*(y i-x i) < rstar) → y ∉ D)
    (u : PParabolic.Space n × ℝ → ℝ) (k H t : ℝ) :
    (1/2:ℝ)^(n+1) * (volume (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r)).toReal ≤
      volume.real (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r ∩ {y | H ≤ H-PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k (y,t)}) := by
  let O : Set (PParabolic.Space n) := {y | ∀ i, 0 < s i*(y i-x i) ∧ s i*(y i-x i) < rstar}
  let A : Set (PParabolic.Space n) := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r ∩ {y | H ≤ H-PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k (y,t)}
  have hsub : PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r ∩ O ⊆ A := by
    rintro y ⟨hy,ho⟩
    refine ⟨hy, ?_⟩
    have hyD := horth y ho
    simp [PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation, hyD]
  have hfinite : volume A ≠ ⊤ := by
    have h : (volume : Measure (PParabolic.Space n)) A ≤ volume (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r) :=
      measure_mono (show A ⊆ PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r from Set.inter_subset_left)
    rw [PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.volume_cube x hr] at h
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have hm : (volume (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r ∩ O)).toReal ≤ (volume A).toReal :=
    ENNReal.toReal_mono hfinite (measure_mono hsub)
  have hmass : (volume (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r ∩ O)).toReal =
      (1/2:ℝ)^n * (volume (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r)).toReal :=
    PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_exterior_orthant_measure x hr rstar hrstar s hs
  have hcoef : (1/2:ℝ)^(n+1) ≤ (1/2:ℝ)^n := by
    rw [pow_succ]
    nlinarith [pow_nonneg (show (0:ℝ) ≤ 1/2 by norm_num) n]
  have hv : 0 ≤ (volume (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r)).toReal := ENNReal.toReal_nonneg
  have hless := mul_le_mul_of_nonneg_right hcoef hv
  change (1/2:ℝ)^(n+1) * (volume (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r)).toReal ≤ (volume A).toReal
  linarith

end Wiener.Resolutivity.Dirichlet
