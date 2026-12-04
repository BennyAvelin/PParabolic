/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Sufficiency.IntrinsicTest
namespace Wiener
end Wiener
namespace Wiener.Sufficiency
end Wiener.Sufficiency

public section

/-! The singular-range spatial and time estimates place the later source
cylinder inside the earlier open core and receiver at the fixed singular scale. -/

noncomputable section
namespace Wiener.Sufficiency
open Set MeasureTheory Wiener
open scoped BigOperators ENNReal

/-- The singular-range spatial and time estimates place the closure of the later source cylinder inside the earlier open core and the source receiver. -/
theorem _root_.PParabolic.Boundary.Internal.Sufficiency.singular_cylinder_containment_proof_step {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val) (hp2 : p.val < 2)
    (T : PParabolic.IntrinsicData n p) (j k m : ℕ) (qj qk η : ℝ)
    (hqj : 0 < qj) (hqk : 0 < qk) (hjk : j < k)
    (hgap : m ≤ k - j)
    (hradius : PParabolic.intrinsicRadius p k qk hqk ≤
      PParabolic.intrinsicRadius p j qj hqj / 128)
    (heta : 5 * (2 : ℝ)⁻¹ ^ m < η) :
    let sj := PParabolic.intrinsicTime j
    let sk := PParabolic.intrinsicTime k
    let rj := PParabolic.intrinsicRadius p j qj hqj
    let rk := PParabolic.intrinsicRadius p k qk hqk
    let Qk := PParabolic.intrinsicTestCylinder T k qk hqk
    8 * T.scale * rk = 64 * rk ∧
    64 * rk ≤ rj / 2 ∧ rj / 2 < rj ∧
    5 * sk ≤ 5 * (2 : ℝ)⁻¹ ^ m * sj ∧
    5 * (2 : ℝ)⁻¹ ^ m * sj < η * sj ∧
    sk < η * sj ∧
    closure (Set.Ioo (-5 * sk) sk) ⊆ Set.Ioo (-η * sj) (η * sj) ∧
    Qk = PParabolic.euclideanBall (n := n) (64 * rk) ×ˢ Set.Ioo (-5 * sk) sk ∧
    closure Qk ⊆ PParabolic.euclideanBall (n := n) rj ×ˢ Set.Ioo (-η * sj) (η * sj) ∧
    PParabolic.euclideanBall (n := n) rj ×ˢ Set.Ioo (-η * sj) (η * sj) ⊆
      PParabolic.euclideanBall (n := n) rj ×ˢ Set.Icc (-η * sj) (η * sj) ∧
    closure Qk ⊆ PParabolic.euclideanBall (n := n) rj ×ˢ Set.Icc (-η * sj) (η * sj) := by
  classical
  let hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨
      2 < p.val := Or.inl ⟨hpc, hp2⟩
  let sj : ℝ := PParabolic.intrinsicTime j
  let sk : ℝ := PParabolic.intrinsicTime k
  let rj : ℝ := PParabolic.intrinsicRadius p j qj hqj
  let rk : ℝ := PParabolic.intrinsicRadius p k qk hqk
  let Qk : Set (PParabolic.Space n × ℝ) := PParabolic.intrinsicTestCylinder T k qk hqk
  have hsj : 0 < sj := by
    dsimp [sj]
    exact (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j qj hqj).1
  have hsk : 0 < sk := by
    dsimp [sk]
    exact (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p k qk hqk).1
  have hrj : 0 < rj := by
    dsimp [rj]
    exact (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j qj hqj).2.1
  have hrk : 0 < rk := by
    dsimp [rk]
    exact (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p k qk hqk).2.1
  have hscale : T.scale = 8 := T.singular_scale hp2
  have hk : 1 ≤ k := by omega
  have hgapPow : k - j = m + (k - j - m) := by omega
  let b : ℝ := (2 : ℝ)⁻¹
  have hb0 : 0 ≤ b := by norm_num [b]
  have hb1 : b ≤ 1 := by norm_num [b]
  have hpow : b ^ (k - j) ≤ b ^ m := by
    rw [hgapPow, pow_add]
    have htail : b ^ (k - j - m) ≤ 1 := pow_le_one₀ hb0 hb1
    calc
      b ^ m * b ^ (k - j - m) ≤ b ^ m * 1 :=
        mul_le_mul_of_nonneg_left htail (pow_nonneg hb0 _)
      _ = b ^ m := by simp
  have htime : sk = b ^ (k - j) * sj := by
    dsimp [sj, sk, PParabolic.intrinsicTime]
    calc
      b ^ k = b ^ (k - j + j) := by congr 1; omega
      _ = b ^ (k - j) * b ^ j := by rw [pow_add]
  have hskBound : sk ≤ b ^ m * sj := by
    rw [htime]
    exact mul_le_mul_of_nonneg_right hpow hsj.le
  have h5Bound : 5 * sk ≤ 5 * b ^ m * sj := by
    nlinarith [hskBound]
  have hetaPow : b ^ m < η := by
    change (2 : ℝ)⁻¹ ^ m < η
    nlinarith [heta, pow_nonneg (by norm_num : 0 ≤ (2 : ℝ)⁻¹) m]
  have h5Strict : 5 * b ^ m * sj < η * sj :=
    mul_lt_mul_of_pos_right heta hsj
  have hskStrict : sk < η * sj := by
    calc
      sk ≤ b ^ m * sj := hskBound
      _ < η * sj := mul_lt_mul_of_pos_right hetaPow hsj
  have hRbound : 64 * rk ≤ rj / 2 := by
    dsimp [rj, rk] at *
    nlinarith [hradius]
  have hRstrict : rj / 2 < rj := by nlinarith [hrj]
  have hQsource : PParabolic.intrinsicTestCylinder T k qk hqk =
      PParabolic.euclideanBall (n := n) (8 * T.scale * rk) ×ˢ Set.Ioo (-5 * sk) sk := by
    have hcomp :=
      PParabolic.Boundary.Internal.Sufficiency.sufficiency_intrinsic_definition_composition hn p hp T qk hqk k hk
    have hqcomp := hcomp.2.1 qk hqk
    simpa [sj, sk, rk, PParabolic.intrinsicTime] using hqcomp.2.2.1
  have hQformula : Qk =
      PParabolic.euclideanBall (n := n) (64 * rk) ×ˢ Set.Ioo (-5 * sk) sk := by
    dsimp [Qk]
    rw [hQsource, hscale]
    congr 1
    ring_nf
  have hcontinuous : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using
      (PParabolic.HilbertVec.ofVecL n).continuous.norm
  have hclosedSpatial :
      closure (PParabolic.euclideanBall (n := n) (64 * rk)) ⊆
        {x : PParabolic.Space n | PParabolic.spatialLength x ≤ 64 * rk} := by
    apply closure_minimal
    · intro x hx
      exact (show PParabolic.spatialLength x < 64 * rk from hx).le
    · exact isClosed_le hcontinuous continuous_const
  have hspatial : closure (PParabolic.euclideanBall (n := n) (64 * rk)) ⊆
      PParabolic.euclideanBall (n := n) rj := by
    intro x hx
    exact (hclosedSpatial hx).trans_lt (lt_of_le_of_lt hRbound hRstrict)
  have hclosedTime :
      closure (Set.Ioo (-5 * sk) sk) ⊆ Set.Ioo (-η * sj) (η * sj) := by
    have hsub : Set.Ioo (-5 * sk) sk ⊆ Set.Icc (-5 * sk) sk := by
      intro t ht
      exact ⟨ht.1.le, ht.2.le⟩
    have hclosure :
        closure (Set.Ioo (-5 * sk) sk) ⊆ Set.Icc (-5 * sk) sk :=
      closure_minimal hsub isClosed_Icc
    intro t ht
    rcases hclosure ht with ⟨htlo, hthi⟩
    constructor <;> nlinarith [h5Strict, hskStrict]
  have hclosureProduct :
      closure Qk ⊆ closure (PParabolic.euclideanBall (n := n) (64 * rk)) ×ˢ
        closure (Set.Ioo (-5 * sk) sk) := by
    have hQsub : Qk ⊆ closure (PParabolic.euclideanBall (n := n) (64 * rk)) ×ˢ
        closure (Set.Ioo (-5 * sk) sk) := by
      intro z hz
      rw [hQformula] at hz
      change z.1 ∈ PParabolic.euclideanBall (n := n) (64 * rk) ∧
        z.2 ∈ Set.Ioo (-5 * sk) sk at hz
      exact ⟨subset_closure hz.1, subset_closure hz.2⟩
    exact closure_minimal hQsub (isClosed_closure.prod isClosed_closure)
  have hopen : closure Qk ⊆
      PParabolic.euclideanBall (n := n) rj ×ˢ Set.Ioo (-η * sj) (η * sj) := by
    intro z hz
    rcases hclosureProduct hz with ⟨hx, ht⟩
    exact ⟨hspatial hx, hclosedTime ht⟩
  have hopenReceiver :
      PParabolic.euclideanBall (n := n) rj ×ˢ Set.Ioo (-η * sj) (η * sj) ⊆
        PParabolic.euclideanBall (n := n) rj ×ˢ Set.Icc (-η * sj) (η * sj) := by
    intro z hz
    exact ⟨hz.1, ⟨hz.2.1.le, hz.2.2.le⟩⟩
  refine ⟨?_, hRbound, hRstrict, ?_, ?_, hskStrict, hclosedTime,
    hQformula, hopen, hopenReceiver, ?_⟩
  · rw [hscale]
    norm_num
  · simpa [b] using h5Bound
  · simpa [b] using h5Strict
  · exact hopen.trans hopenReceiver

end Wiener.Sufficiency
