/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Supersolutions.Classes

/-! Continuous minorants built from compact infimal convolution. -/

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal ContDiff

namespace Wiener.Comparison

/-- Public compact infimal-convolution kernel used by the continuous-minorant construction. -/
@[expose] def minorantConvolution {n : ℕ} (K : Set (PParabolic.Space n × ℝ))
    (w : PParabolic.Space n × ℝ → ℝ) (j : ℕ) (x : PParabolic.Space n × ℝ) : ℝ :=
  sInf (Set.range fun y : K => w y.1 + (j : ℝ) * dist x y.1)

/-- Nonnegative data make the infimal-convolution costs bounded below. -/
theorem minorantConvolution_cost_bddBelow {n : ℕ}
    (K : Set (PParabolic.Space n × ℝ)) (w : PParabolic.Space n × ℝ → ℝ)
    (ha : ∀ z ∈ K, 0 ≤ w z) (j : ℕ) (x : PParabolic.Space n × ℝ) :
    BddBelow (Set.range fun y : K => w y.1 + (j : ℝ) * dist x y.1) := by
  refine ⟨0, ?_⟩
  rintro y ⟨z, rfl⟩
  exact add_nonneg (ha z.1 z.2) (mul_nonneg (Nat.cast_nonneg _) (dist_nonneg))

/-- The infimal-convolution cost is lower semicontinuous on `K`. -/
theorem minorantConvolution_lowerSemicontinuousOn_kernel {n : ℕ}
    (K : Set (PParabolic.Space n × ℝ)) (w : PParabolic.Space n × ℝ → ℝ)
    (hw : LowerSemicontinuousOn w K) (j : ℕ) (x : PParabolic.Space n × ℝ) :
    LowerSemicontinuousOn (fun y => w y + (j : ℝ) * dist x y) K := by
  apply hw.add
  exact (continuous_const.mul (LipschitzWith.dist_right x).continuous).continuousOn.lowerSemicontinuousOn

/-- A compact lower semicontinuous kernel attains its infimal-convolution value. -/
theorem minorantConvolution_exists_min {n : ℕ}
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K) (hKn : K.Nonempty)
    (w : PParabolic.Space n × ℝ → ℝ) (hw : LowerSemicontinuousOn w K)
    (ha : ∀ z ∈ K, 0 ≤ w z) (j : ℕ) (x : PParabolic.Space n × ℝ) :
    ∃ y ∈ K, minorantConvolution K w j x = w y + (j : ℝ) * dist x y := by
  obtain ⟨y, hy, hymin⟩ := LowerSemicontinuousOn.exists_isMinOn hKn hK
    (minorantConvolution_lowerSemicontinuousOn_kernel K w hw j x)
  refine ⟨y, hy, ?_⟩
  have hmem : w y + (j : ℝ) * dist x y ∈
      Set.range fun z : K => w z.1 + (j : ℝ) * dist x z.1 := ⟨⟨y, hy⟩, rfl⟩
  have hne : (Set.range fun z : K => w z.1 + (j : ℝ) * dist x z.1).Nonempty := ⟨_, hmem⟩
  have hleft := csInf_le (minorantConvolution_cost_bddBelow K w ha j x) hmem
  have hright := le_csInf hne (by
    rintro a ⟨z, rfl⟩
    exact hymin z.2)
  exact le_antisymm hleft hright

/-- The infimal convolution is nonnegative when its data are nonnegative. -/
theorem minorantConvolution_nonneg {n : ℕ}
    (K : Set (PParabolic.Space n × ℝ)) (hKn : K.Nonempty)
    (w : PParabolic.Space n × ℝ → ℝ) (ha : ∀ z ∈ K, 0 ≤ w z)
    (j : ℕ) (x : PParabolic.Space n × ℝ) : 0 ≤ minorantConvolution K w j x := by
  apply le_csInf
  · rcases hKn with ⟨z, hz⟩
    exact ⟨w z + (j : ℝ) * dist x z, ⟨⟨z, hz⟩, rfl⟩⟩
  · rintro a ⟨z, rfl⟩
    exact add_nonneg (ha z.1 z.2) (mul_nonneg (Nat.cast_nonneg _) (dist_nonneg))

/-- Bounded lower-semicontinuous data on a compact set admit increasing continuous minorants.
function has increasing nonnegative continuous minorants. This is the
infimal-convolution step used before compact obstacle potentials. -/
private theorem exists_increasing_continuous_minorants_on_compact {n : ℕ}
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (w : PParabolic.Space n × ℝ → ℝ) (hw : LowerSemicontinuousOn w K)
    (a : ℝ) (ha : ∀ z ∈ K, 0 ≤ w z ∧ w z ≤ a) :
    ∃ h : ℕ → PParabolic.Space n × ℝ → ℝ,
      (∀ j, Continuous (h j) ∧ ∀ z ∈ K, 0 ≤ h j z ∧ h j z ≤ w z) ∧
      (∀ z ∈ K, Monotone (fun j => h j z) ∧
        Tendsto (fun j => h j z) atTop (𝓝 (w z))) := by
  classical
  by_cases hKn : K.Nonempty
  · let h : ℕ → PParabolic.Space n × ℝ → ℝ := fun j x => minorantConvolution K w j x
    refine ⟨h, ?_, ?_⟩
    · intro j
      constructor
      · have hLip : LipschitzWith (Real.toNNReal (j : ℝ)) (h j) := by
          apply LipschitzWith.of_le_add_mul' (j : ℝ)
          intro x y
          obtain ⟨z, hz, hzval⟩ := minorantConvolution_exists_min K hK hKn w hw
            (fun z hz => (ha z hz).1) j y
          have htri : dist x z ≤ dist x y + dist y z := dist_triangle x y z
          calc
            h j x ≤ w z + (j : ℝ) * dist x z := by
              dsimp [h, minorantConvolution]
              exact csInf_le (minorantConvolution_cost_bddBelow K w
                (fun z hz => (ha z hz).1) j x) ⟨⟨z, hz⟩, rfl⟩
            _ ≤ (w z + (j : ℝ) * dist y z) + (j : ℝ) * dist x y := by
              calc
                w z + (j : ℝ) * dist x z ≤
                    w z + (j : ℝ) * (dist x y + dist y z) :=
                  add_le_add_right (mul_le_mul_of_nonneg_left htri (Nat.cast_nonneg _)) _
                _ = _ := by ring
            _ = h j y + (j : ℝ) * dist x y := by
              rw [← hzval]
        exact hLip.continuous
      · intro z hz
        constructor
        · exact minorantConvolution_nonneg K hKn w (fun z hz => (ha z hz).1) j z
        · have hmem : w z + (j : ℝ) * dist z z ∈
              Set.range fun y : K => w y.1 + (j : ℝ) * dist z y.1 :=
              ⟨⟨z, hz⟩, rfl⟩
          have hle := csInf_le (minorantConvolution_cost_bddBelow K w
            (fun z hz => (ha z hz).1) j z) hmem
          simpa [h, minorantConvolution] using hle
    · intro z hz
      constructor
      · apply monotone_nat_of_le_succ
        intro j
        dsimp [h]
        apply le_csInf
        · rcases hKn with ⟨y, hy⟩
          exact ⟨w y + ((j + 1 : ℕ) : ℝ) * dist z y, ⟨⟨y, hy⟩, rfl⟩⟩
        · rintro b ⟨y, rfl⟩
          have hj : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ j
          have hle := csInf_le (minorantConvolution_cost_bddBelow K w
            (fun y hy => (ha y hy).1) j z) (show w y.1 + (j : ℝ) * dist z y.1 ∈
              Set.range fun y : K => w y.1 + (j : ℝ) * dist z y.1 from ⟨y, rfl⟩)
          calc
            minorantConvolution K w j z ≤ w y.1 + (j : ℝ) * dist z y.1 := hle
            _ ≤ w y.1 + ((j + 1 : ℕ) : ℝ) * dist z y.1 :=
              add_le_add_right (mul_le_mul_of_nonneg_right hj (dist_nonneg)) _
      · have hupper (j : ℕ) : h j z ≤ w z := by
          dsimp [h, minorantConvolution]
          have hmem : w z + (j : ℝ) * dist z z ∈
              Set.range fun y : K => w y.1 + (j : ℝ) * dist z y.1 := ⟨⟨z, hz⟩, rfl⟩
          have hle := csInf_le (minorantConvolution_cost_bddBelow K w
            (fun y hy => (ha y hy).1) j z) hmem
          simpa [dist_self] using hle
        have happrox : ∀ b : ℝ, b < w z → ∃ j : ℕ, b ≤ h j z := by
          intro b hb
          by_cases hb0 : b < 0
          · exact ⟨0, (le_trans (le_of_lt hb0)
              (minorantConvolution_nonneg K hKn w (fun y hy => (ha y hy).1) 0 z))⟩
          · have hbnonneg : 0 ≤ b := le_of_not_gt hb0
            have hnear : {y | b < w y} ∈ 𝓝[K] z := hw z hz b hb
            obtain ⟨δ, hδ, hδsub⟩ := (Metric.mem_nhdsWithin_iff).mp hnear
            obtain ⟨j, hj⟩ := exists_nat_gt (b / δ)
            have hbj : b < (j : ℝ) * δ := (div_lt_iff₀ hδ).mp hj
            have hcost : ∀ y ∈ K, b ≤ w y + (j : ℝ) * dist z y := by
              intro y hy
              by_cases hclose : dist z y < δ
              · have hclose' : dist y z < δ := by simpa [dist_comm] using hclose
                have hwy : b < w y := hδsub ⟨Metric.mem_ball.mpr hclose', hy⟩
                exact le_trans hwy.le (le_add_of_nonneg_right
                  (mul_nonneg (Nat.cast_nonneg _) (dist_nonneg)))
              · have hδdist : δ ≤ dist z y := le_of_not_gt hclose
                calc
                  b ≤ (j : ℝ) * δ := hbj.le
                  _ ≤ (j : ℝ) * dist z y := mul_le_mul_of_nonneg_left hδdist (Nat.cast_nonneg _)
                  _ ≤ w y + (j : ℝ) * dist z y := le_add_of_nonneg_left (ha y hy).1
            have hle : b ≤ minorantConvolution K w j z := by
              apply le_csInf
              · rcases hKn with ⟨y, hy⟩
                exact ⟨w y + (j : ℝ) * dist z y, ⟨⟨y, hy⟩, rfl⟩⟩
              · rintro c ⟨y, rfl⟩
                exact hcost y.1 y.2
            exact ⟨j, hle⟩
        have hbd : BddAbove (Set.range fun j : ℕ => h j z) :=
          ⟨w z, by rintro b ⟨j, rfl⟩; exact hupper j⟩
        have hmono : Monotone (fun j : ℕ => h j z) :=
          monotone_nat_of_le_succ (by
            intro j
            dsimp [h]
            apply le_csInf
            · rcases hKn with ⟨y, hy⟩
              exact ⟨w y + ((j + 1 : ℕ) : ℝ) * dist z y, ⟨⟨y, hy⟩, rfl⟩⟩
            · rintro b ⟨y, rfl⟩
              have hj : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ j
              have hle := csInf_le (minorantConvolution_cost_bddBelow K w
                (fun y hy => (ha y hy).1) j z) ⟨y, rfl⟩
              calc
                minorantConvolution K w j z ≤ w y.1 + (j : ℝ) * dist z y.1 := hle
                _ ≤ w y.1 + ((j + 1 : ℕ) : ℝ) * dist z y.1 :=
                  add_le_add_right (mul_le_mul_of_nonneg_right hj (dist_nonneg)) _)
        have hsup : (⨆ j : ℕ, h j z) = w z := by
          apply le_antisymm
          · exact ciSup_le hupper
          · by_contra hnot
            have hlt : (⨆ j : ℕ, h j z) < w z := lt_of_not_ge hnot
            obtain ⟨b, hsupb, hbw⟩ := exists_between hlt
            obtain ⟨j, hj⟩ := happrox b hbw
            have hle : b ≤ ⨆ j : ℕ, h j z := le_trans hj (le_ciSup hbd j)
            exact (not_lt_of_ge hle) hsupb
        have htend : Tendsto (fun j : ℕ => h j z) atTop (𝓝 (⨆ j : ℕ, h j z)) :=
          tendsto_atTop_ciSup hmono hbd
        simpa [hsup] using htend
  · let h : ℕ → PParabolic.Space n × ℝ → ℝ := fun _ _ => 0
    refine ⟨h, ?_, ?_⟩
    · intro j
      constructor
      · exact continuous_const
      · intro z hz
        exact (hKn ⟨z, hz⟩).elim
    · intro z hz
      exact (hKn ⟨z, hz⟩).elim

end Wiener.Comparison
