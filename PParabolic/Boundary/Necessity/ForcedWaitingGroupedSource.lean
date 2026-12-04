/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.GrowthShortTime
public import PParabolic.Boundary.Necessity.IterationTimeIdentities
public import PParabolic.Analysis.Series.Geometric
import PParabolic.Boundary.Necessity.VariantGrowth
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open MeasureTheory Set Wiener LocalEnergy.Weak
open scoped BigOperators

/-- Additivity of the actual spacetime source integral across one time slice. -/
private theorem cylinder_integral_split {n : ℕ} (D : Set (PParabolic.Space n)) (a b c : ℝ)
    (hab : a ≤ b) (hbc : b ≤ c) (f : PParabolic.Space n × ℝ → ℝ)
    (hf : Integrable f (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c)) :
    (∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c) =
      (∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) +
      (∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c) := by
  have hd : Disjoint (Ioc a b) (Ioc b c) := by
    apply disjoint_left.mpr
    intro x hx hy
    exact (not_lt_of_ge hx.2) hy.1
  have ht : (volume : Measure ℝ).restrict (Ioo a c) =
      (volume : Measure ℝ).restrict (Ioo a b) +
        (volume : Measure ℝ).restrict (Ioo b c) := by
    rw [restrict_Ioo_eq_restrict_Ioc, restrict_Ioo_eq_restrict_Ioc,
      restrict_Ioo_eq_restrict_Ioc, ← Measure.restrict_union hd measurableSet_Ioc,
      Ioc_union_Ioc_eq_Ioc hab hbc]
  have hm : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c = PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b + PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c := by
    simp only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, ht, Measure.prod_add]
  have hleft : Integrable f (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := by
    apply hf.mono_measure
    rw [hm]
    exact Measure.le_add_right le_rfl
  have hright : Integrable f (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c) := by
    apply hf.mono_measure
    rw [hm]
    exact Measure.le_add_left le_rfl
  rw [hm, integral_add_measure hleft hright]

/-- The spacetime integral over a finite consecutive partition. -/
private theorem cylinder_integral_finite_partition {n : ℕ} (D : Set (PParabolic.Space n))
    (t : ℕ → ℝ) (ht : Monotone t) (f : PParabolic.Space n × ℝ → ℝ) (m : ℕ)
    (hf : Integrable f (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (t 0) (t m))) :
    (∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (t 0) (t m)) =
      ∑ i ∈ Finset.range m, ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (t i) (t (i+1)) := by
  induction m with
  | zero =>
      simp [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure]
  | succ m ih =>
      have hm : t m ≤ t (m+1) := ht (Nat.le_succ m)
      have h0 : t 0 ≤ t m := ht (Nat.zero_le m)
      have hsub : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (t 0) (t m) ≤
          PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (t 0) (t (m+1)) :=
        PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono Subset.rfl (Ioo_subset_Ioo_right hm)
      have he := cylinder_integral_split D (t 0) (t m) (t (m+1)) h0 hm f hf
      rw [he, ih (hf.mono_measure hsub), Finset.sum_range_succ]

/-- The source dyadic time slices are strictly increasing. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.iteration_time_strict_mono : StrictMono PParabolic.Boundary.Necessity.iterationTime := by
  apply strictMono_int_of_lt_succ
  intro j
  have h := PParabolic.Capacity.Internal.Necessity.dyadicTime_predecessor (j+1)
  have hp := PParabolic.Capacity.Internal.Necessity.dyadicTime_pos (j+1)
  have he : (j+1)-1 = j := by omega
  rw [he] at h
  dsimp [PParabolic.Boundary.Necessity.iterationTime]
  linarith

/-- Partition a grouped source cylinder at its actual dyadic time slices. -/
private theorem cylinder_integral_dyadic_partition {n : ℕ} (D : Set (PParabolic.Space n))
    (j : ℤ) (m : ℕ) (f : PParabolic.Space n × ℝ → ℝ)
    (hf : Integrable f (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (PParabolic.Boundary.Necessity.iterationTime j) (PParabolic.Boundary.Necessity.iterationTime (j+m)))) :
    (∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (PParabolic.Boundary.Necessity.iterationTime j) (PParabolic.Boundary.Necessity.iterationTime (j+m))) =
      ∑ i ∈ Finset.range m, ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D
        (PParabolic.Boundary.Necessity.iterationTime (j+i)) (PParabolic.Boundary.Necessity.iterationTime (j+(i+1))) := by
  let t : ℕ → ℝ := fun i => PParabolic.Boundary.Necessity.iterationTime (j+i)
  have ht : Monotone t := by
    intro a b hab
    apply PParabolic.Boundary.Internal.Necessity.iteration_time_strict_mono.monotone
    have hcast : (a : ℤ) ≤ (b : ℤ) := by exact_mod_cast hab
    omega
  have hf' : Integrable f (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (t 0) (t m)) := by
    simpa only [t, Nat.cast_zero, add_zero] using hf
  have hh := cylinder_integral_finite_partition D t ht f m hf'
  simpa only [t, Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one] using hh

/-- Summation of the actual source bounds over a grouped dyadic cylinder. -/
private theorem grouped_source_finite_sum_bound {n : ℕ} (p ε : ℝ)
    (j : ℤ) (m : ℕ) (R : ℝ) (f : PParabolic.Space n × ℝ → ℝ)
    (hf : Integrable f (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R)
      (PParabolic.Boundary.Necessity.iterationTime j) (PParabolic.Boundary.Necessity.iterationTime (j+m))))
    (hsource : ∀ k : ℤ,
      (∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R)
        (PParabolic.Boundary.Necessity.iterationTime (k-1)) (PParabolic.Boundary.Necessity.iterationTime k)) ≤
      ε * R ^ PParabolic.Capacity.Internal.Necessity.growthNu n p * PParabolic.Capacity.Necessity.dyadicTime k ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p)) :
    (∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R)
      (PParabolic.Boundary.Necessity.iterationTime j) (PParabolic.Boundary.Necessity.iterationTime (j+m))) ≤
      ε * R ^ PParabolic.Capacity.Internal.Necessity.growthNu n p *
        ∑ i ∈ Finset.range m, PParabolic.Capacity.Necessity.dyadicTime (j+(i+1)) ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p) := by
  rw [cylinder_integral_dyadic_partition (PParabolic.euclideanBall R) j m f hf,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hh := hsource (j+(i+1))
  have he : j + ((i : ℤ)+1)-1 = j+i := by omega
  rw [he] at hh
  exact hh
/-- A geometric bound uniform in the number of grouped dyadic strips. -/
private theorem grouped_dyadic_geometric_bound (p : ℝ) (hp : 2 < p) (m : ℕ) :
    (∑ i ∈ Finset.range m, ((2 : ℝ) ^ (-(1 / (p - 2)))) ^ i) ≤
      1 / (1 - (2 : ℝ) ^ (-(1 / (p - 2)))) := by
  let q : ℝ := (2 : ℝ) ^ (-(1 / (p - 2)))
  have hq : 0 ≤ q := (Real.rpow_pos_of_pos (by norm_num) _).le
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (neg_neg_of_pos (div_pos zero_lt_one (sub_pos.mpr hp)))
  have hs := summable_geometric_of_lt_one hq hq1
  calc
    (∑ i ∈ Finset.range m, q ^ i) ≤ ∑' i : ℕ, q ^ i :=
      hs.sum_le_tsum _ (fun i _ => pow_nonneg hq i)
    _ = 1 / (1 - q) := by simpa only [one_div] using tsum_geometric_of_lt_one hq hq1


/-- Source dyadic powers form a reversed geometric sum at the endpoint. -/
private theorem grouped_dyadic_power_sum (p : ℝ) (j : ℤ) (m : ℕ) :
    (∑ i ∈ Finset.range m, PParabolic.Capacity.Necessity.dyadicTime (j+(i+1)) ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p)) =
      PParabolic.Capacity.Necessity.dyadicTime (j+m) ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p) *
        (∑ i ∈ Finset.range m, ((2 : ℝ) ^ (-(1 / (p - 2)))) ^ i) := by
  rw [Finset.mul_sum, ← Finset.sum_range_reflect (fun i : ℕ =>
    PParabolic.Capacity.Necessity.dyadicTime (j+m) ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p) *
      ((2 : ℝ) ^ (-(1 / (p - 2)))) ^ i) m]
  apply Finset.sum_congr rfl
  intro i hi
  have him : i < m := Finset.mem_range.mp hi
  have hcast : ((m - 1 - i : ℕ) : ℝ) = (m : ℝ) - 1 - (i : ℝ) := by
    have h1 : 1 ≤ m := by omega
    have h2 : i ≤ m - 1 := by omega
    rw [Nat.cast_sub h2, Nat.cast_sub h1]
    norm_num
  unfold PParabolic.Capacity.Necessity.dyadicTime PParabolic.Capacity.Internal.Necessity.growthDelta
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 1
  push_cast
  rw [hcast]
  ring

/-- The grouped source budget, uniformly in the number of dyadic strips. -/
private theorem grouped_source_radius_bound {n : ℕ} (p ε : ℝ) (hp : 2 < p)
    (hε : 0 ≤ ε) (j : ℤ) (m : ℕ) (R : ℝ) (hR : 0 < R)
    (f : PParabolic.Space n × ℝ → ℝ)
    (hf : Integrable f (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R)
      (PParabolic.Boundary.Necessity.iterationTime j) (PParabolic.Boundary.Necessity.iterationTime (j+m))))
    (hsource : ∀ k : ℤ,
      (∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R)
        (PParabolic.Boundary.Necessity.iterationTime (k-1)) (PParabolic.Boundary.Necessity.iterationTime k)) ≤
      ε * R ^ PParabolic.Capacity.Internal.Necessity.growthNu n p * PParabolic.Capacity.Necessity.dyadicTime k ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p)) :
    R ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) *
      (∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R)
        (PParabolic.Boundary.Necessity.iterationTime j) (PParabolic.Boundary.Necessity.iterationTime (j+m))) ≤
      (1 / (1 - (2 : ℝ) ^ (-(1 / (p - 2))))) * ε *
        PParabolic.Capacity.Necessity.dyadicTime (j+m) ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p) := by
  have hs := grouped_source_finite_sum_bound p ε j m R f hf hsource
  rw [grouped_dyadic_power_sum] at hs
  have hg := grouped_dyadic_geometric_bound p hp m
  have hr : 0 < R ^ PParabolic.Capacity.Internal.Necessity.growthNu n p := Real.rpow_pos_of_pos hR _
  have ht : 0 ≤ PParabolic.Capacity.Necessity.dyadicTime (j+m) ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p) :=
    Real.rpow_nonneg (PParabolic.Capacity.Internal.Necessity.dyadicTime_pos _).le _
  have hsum := mul_le_mul_of_nonneg_left hg ht
  have hsum' := mul_le_mul_of_nonneg_left hsum (mul_nonneg hε hr.le)
  have hh := le_trans hs hsum'
  have hn : 0 ≤ R ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) := Real.rpow_nonneg hR.le _
  have hh' := mul_le_mul_of_nonneg_left hh hn
  have hid : R ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) * R ^ PParabolic.Capacity.Internal.Necessity.growthNu n p = 1 := by
    rw [Real.rpow_neg hR.le, inv_mul_cancel₀ hr.ne']
  calc
    _ ≤ R ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) *
      (ε * R ^ PParabolic.Capacity.Internal.Necessity.growthNu n p *
        (PParabolic.Capacity.Necessity.dyadicTime (j+m) ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p) *
          (1 / (1 - (2 : ℝ) ^ (-(1 / (p - 2))))))) := hh'
    _ = _ := by rw [show R ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) *
          (ε * R ^ PParabolic.Capacity.Internal.Necessity.growthNu n p *
            (PParabolic.Capacity.Necessity.dyadicTime (j+m) ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p) *
              (1 / (1 - (2 : ℝ) ^ (-(1 / (p - 2))))))) =
          (R ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) * R ^ PParabolic.Capacity.Internal.Necessity.growthNu n p) *
            ((1 / (1 - (2 : ℝ) ^ (-(1 / (p - 2))))) * ε *
              PParabolic.Capacity.Necessity.dyadicTime (j+m) ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p)) by ring, hid, one_mul]

/-- Grouped source norm on the actual source cylinders. -/
private theorem grouped_source_norm_bound {n : ℕ} (p ε : ℝ) (hp : 2 < p)
    (hε : 0 ≤ ε) (j : ℤ) (m : ℕ) (f : PParabolic.Space n × ℝ → ℝ)
    (hf : MemLp f ⊤ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (Set.univ : Set (PParabolic.Space n))
      (PParabolic.Boundary.Necessity.iterationTime j) (PParabolic.Boundary.Necessity.iterationTime (j+m))))
    (hcompact : ∃ K : Set (PParabolic.Space n × ℝ), IsCompact K ∧
      ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (Set.univ : Set (PParabolic.Space n))
        (PParabolic.Boundary.Necessity.iterationTime j) (PParabolic.Boundary.Necessity.iterationTime (j+m)), y ∉ K → f y = 0)
    (hsource : ∀ (R : ℝ), 0 < R → ∀ k : ℤ,
      (∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R)
        (PParabolic.Boundary.Necessity.iterationTime (k-1)) (PParabolic.Boundary.Necessity.iterationTime k)) ≤
      ε * R ^ PParabolic.Capacity.Internal.Necessity.growthNu n p * PParabolic.Capacity.Necessity.dyadicTime k ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p)) :
    let F := Set.range (fun r : {r : ℝ // 0 < r} =>
      r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) * ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r.val)
        (PParabolic.Boundary.Necessity.iterationTime j) (PParabolic.Boundary.Necessity.iterationTime (j+m)))
    BddAbove F ∧
      sSup F ≤ (1 / (1 - (2 : ℝ) ^ (-(1 / (p - 2))))) * ε *
        PParabolic.Capacity.Necessity.dyadicTime (j+m) ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p) := by
  have hi := PParabolic.Boundary.Internal.Necessity.bounded_compact_forcing_integrable f hf hcompact
  let B : ℝ := (1 / (1 - (2 : ℝ) ^ (-(1 / (p - 2))))) * ε *
    PParabolic.Capacity.Necessity.dyadicTime (j+m) ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p)
  have hpoint (r : {r : ℝ // 0 < r}) :
      r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) *
        (∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r.val)
          (PParabolic.Boundary.Necessity.iterationTime j) (PParabolic.Boundary.Necessity.iterationTime (j+m))) ≤ B := by
    apply grouped_source_radius_bound p ε hp hε j m r.val r.property f
    · apply hi.mono_measure
      exact PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (subset_univ _) Subset.rfl
    · exact hsource r.val r.property
  refine ⟨⟨B, ?_⟩, ?_⟩
  · rintro _ ⟨r, rfl⟩
    exact hpoint r
  · apply csSup_le
    · exact Set.range_nonempty _
    · rintro _ ⟨r, rfl⟩
      exact hpoint r

/-- The source endpoint is two times the dyadic scale. -/
private theorem grouped_endpoint_normalization (p : ℝ) (j : ℤ) (m : ℕ) :
    (2 : ℝ) ^ PParabolic.Capacity.Internal.Necessity.growthDelta p * (2 * PParabolic.Capacity.Necessity.dyadicTime (j+m)) ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p) =
      PParabolic.Capacity.Necessity.dyadicTime (j+m) ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p) := by
  have hs : 0 ≤ PParabolic.Capacity.Necessity.dyadicTime (j+m) := (PParabolic.Capacity.Internal.Necessity.dyadicTime_pos _).le
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hs]
  have he : (2 : ℝ) ^ PParabolic.Capacity.Internal.Necessity.growthDelta p * (2 : ℝ) ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    simp
  calc
    _ = ((2 : ℝ) ^ PParabolic.Capacity.Internal.Necessity.growthDelta p * (2 : ℝ) ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p)) *
        PParabolic.Capacity.Necessity.dyadicTime (j+m) ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p) := by ring
    _ = _ := by rw [he, one_mul]

/-- The grouped endpoint contracts by the source factor. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.grouped_endpoint_ratio (j : ℤ) (m : ℕ) :
    2 * PParabolic.Capacity.Necessity.dyadicTime (j+m) = (2 : ℝ) ^ (-(m : ℝ)) * (2 * PParabolic.Capacity.Necessity.dyadicTime j) := by
  unfold PParabolic.Capacity.Necessity.dyadicTime
  have he : -((j+(m : ℤ) : ℤ) : ℝ) = -(j : ℝ) + -(m : ℝ) := by push_cast; ring
  rw [he, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  ring

/-- The grouped source estimate, including its actual dyadic partition and endpoint. -/
private theorem grouped_source_estimate {n : ℕ} (p : ℝ) (hp : 2 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ε : ℝ) (_hε : 0 ≤ ε)
      (f : PParabolic.Space n × ℝ → ℝ)
      (_hf : ∀ a b : ℝ, MemLp f ⊤ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (Set.univ : Set (PParabolic.Space n)) a b))
      (_hcompact : ∃ K : Set (PParabolic.Space n × ℝ), IsCompact K ∧ ∀ z, z ∉ K → f z = 0)
      (_hsource : ∀ (R : ℝ), 0 < R → ∀ k : ℤ,
        (∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R)
          (PParabolic.Boundary.Necessity.iterationTime (k-1)) (PParabolic.Boundary.Necessity.iterationTime k)) ≤
        ε * R ^ PParabolic.Capacity.Internal.Necessity.growthNu n p * PParabolic.Capacity.Necessity.dyadicTime k ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p)),
      ∀ (j : ℤ) (m : ℕ),
        (2 * PParabolic.Capacity.Necessity.dyadicTime (j+m) = (2 : ℝ) ^ (-(m : ℝ)) * (2 * PParabolic.Capacity.Necessity.dyadicTime j)) ∧
        (∀ R : ℝ, 0 < R →
          (∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R)
            (PParabolic.Boundary.Necessity.iterationTime j) (PParabolic.Boundary.Necessity.iterationTime (j+m))) =
          ∑ i ∈ Finset.range m, ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R)
            (PParabolic.Boundary.Necessity.iterationTime (j+i)) (PParabolic.Boundary.Necessity.iterationTime (j+(i+1)))) ∧
        (let F := Set.range (fun r : {r : ℝ // 0 < r} =>
          r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) * ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r.val)
            (PParabolic.Boundary.Necessity.iterationTime j) (PParabolic.Boundary.Necessity.iterationTime (j+m)))
         BddAbove F ∧ sSup F ≤ C * ε *
          (2 * PParabolic.Capacity.Necessity.dyadicTime (j+m)) ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p)) := by
  let q : ℝ := (2 : ℝ) ^ (-(1 / (p - 2)))
  have hq : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (neg_neg_of_pos (div_pos zero_lt_one (sub_pos.mpr hp)))
  let C : ℝ := (1 / (1-q)) * (2 : ℝ) ^ PParabolic.Capacity.Internal.Necessity.growthDelta p
  have hC : 0 < C := mul_pos (one_div_pos.mpr (sub_pos.mpr hq))
    (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨C,hC,?_⟩
  intro ε hε f hf hcompact hsource j m
  obtain ⟨K,hK,hzero⟩ := hcompact
  have hcomp : ∃ K : Set (PParabolic.Space n × ℝ), IsCompact K ∧
      ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (Set.univ : Set (PParabolic.Space n))
        (PParabolic.Boundary.Necessity.iterationTime j) (PParabolic.Boundary.Necessity.iterationTime (j+m)), y ∉ K → f y = 0 :=
    ⟨K,hK,Filter.Eventually.of_forall hzero⟩
  have hi := PParabolic.Boundary.Internal.Necessity.bounded_compact_forcing_integrable f (hf _ _) hcomp
  have hh := grouped_source_norm_bound p ε hp hε j m f (hf _ _) hcomp hsource
  refine ⟨PParabolic.Boundary.Internal.Necessity.grouped_endpoint_ratio j m, ?_, hh.1, ?_⟩
  · intro R _hR
    apply cylinder_integral_dyadic_partition (PParabolic.euclideanBall R) j m f
    exact hi.mono_measure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (subset_univ _) Subset.rfl)
  · calc
      _ ≤ (1 / (1-q)) * ε * PParabolic.Capacity.Necessity.dyadicTime (j+m) ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p) := hh.2
      _ = C * ε * (2 * PParabolic.Capacity.Necessity.dyadicTime (j+m)) ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p) := by
        dsimp only [C]
        rw [show (1 / (1-q)) * (2 : ℝ) ^ PParabolic.Capacity.Internal.Necessity.growthDelta p * ε *
            (2 * PParabolic.Capacity.Necessity.dyadicTime (j+m)) ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p) =
            (1 / (1-q)) * ε * ((2 : ℝ) ^ PParabolic.Capacity.Internal.Necessity.growthDelta p *
              (2 * PParabolic.Capacity.Necessity.dyadicTime (j+m)) ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p)) by ring,
          grouped_endpoint_normalization]

/-- The source dyadic intervals cover every negative time up to endpoints. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.dyadic_negative_time_cover (t : ℝ) (ht : t < 0) :
    ∃ j : ℤ, PParabolic.Boundary.Necessity.iterationTime j < t ∧ t ≤ PParabolic.Boundary.Necessity.iterationTime (j+1) := by
  let x : ℝ := -t/2
  have hx : 0 < x := by dsimp [x]; linarith
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let a : ℝ := Real.log x / Real.log 2
  let k : ℤ := ⌊a⌋
  have hk : (k : ℝ) ≤ a := Int.floor_le a
  have hk' : a < (k : ℝ) + 1 := Int.lt_floor_add_one a
  have ha : a * Real.log 2 = Real.log x := div_mul_cancel₀ _ hl.ne'
  have hlow : (2 : ℝ) ^ (k : ℝ) ≤ x := by
    apply (Real.log_le_log_iff (Real.rpow_pos_of_pos (by norm_num) _) hx).mp
    rw [Real.log_rpow (by norm_num)]
    have hh := mul_le_mul_of_nonneg_right hk hl.le
    linarith
  have hhigh : x < (2 : ℝ) ^ ((k : ℝ)+1) := by
    apply (Real.log_lt_log_iff hx (Real.rpow_pos_of_pos (by norm_num) _)).mp
    rw [Real.log_rpow (by norm_num)]
    have hh := mul_lt_mul_of_pos_right hk' hl
    linarith
  refine ⟨-k-1, ?_, ?_⟩
  · dsimp [PParabolic.Boundary.Necessity.iterationTime, PParabolic.Capacity.Necessity.dyadicTime]
    have he : -(((-k-1 : ℤ) : ℝ)) = (k : ℝ)+1 := by push_cast; ring
    rw [he]
    dsimp [x] at hhigh
    linarith
  · have he : -k-1+1 = -k := by omega
    rw [he]
    dsimp [PParabolic.Boundary.Necessity.iterationTime, PParabolic.Capacity.Necessity.dyadicTime]
    simp only [Int.cast_neg, neg_neg]
    dsimp [x] at hlow
    linarith

/-- The source paragraph's dyadic grouping and uniform source-norm estimate. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.forced_waiting_grouped_source {n : ℕ} (p : ℝ) (hp : 2 < p) :
    ∃ C : ℝ, 0 < C ∧
    (∀ t : ℝ, t < 0 → ∃ j : ℤ, PParabolic.Boundary.Necessity.iterationTime j < t ∧ t ≤ PParabolic.Boundary.Necessity.iterationTime (j+1)) ∧
    ∀ (ε : ℝ) (_hε : 0 ≤ ε) (f : PParabolic.Space n × ℝ → ℝ)
      (_hf : ∀ a b : ℝ, MemLp f ⊤ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (Set.univ : Set (PParabolic.Space n)) a b))
      (_hcompact : ∃ K : Set (PParabolic.Space n × ℝ), IsCompact K ∧ ∀ z, z ∉ K → f z = 0)
      (_hsource : ∀ (R : ℝ), 0 < R → ∀ k : ℤ,
        (∫ y, f y ∂((volume.restrict (PParabolic.euclideanBall R)).prod
          (volume.restrict (Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime k) (-2 * PParabolic.Capacity.Necessity.dyadicTime k))))) ≤
        ε * R ^ PParabolic.Capacity.Internal.Necessity.growthNu n p * PParabolic.Capacity.Necessity.dyadicTime k ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p)),
      ∀ (j : ℤ) (m : ℕ),
        (2 * PParabolic.Capacity.Necessity.dyadicTime (j+m) = (2 : ℝ) ^ (-(m : ℝ)) * (2 * PParabolic.Capacity.Necessity.dyadicTime j)) ∧
        (∀ R : ℝ, 0 < R →
          (∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R)
            (PParabolic.Boundary.Necessity.iterationTime j) (PParabolic.Boundary.Necessity.iterationTime (j+m))) =
          ∑ i ∈ Finset.range m, ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R)
            (PParabolic.Boundary.Necessity.iterationTime (j+i)) (PParabolic.Boundary.Necessity.iterationTime (j+(i+1)))) ∧
        (let F := Set.range (fun r : {r : ℝ // 0 < r} =>
          r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) * ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r.val)
            (PParabolic.Boundary.Necessity.iterationTime j) (PParabolic.Boundary.Necessity.iterationTime (j+m)))
         BddAbove F ∧ sSup F ≤ C * ε *
          (2 * PParabolic.Capacity.Necessity.dyadicTime (j+m)) ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p)) := by
  obtain ⟨C,hC,H⟩ := Wiener.Necessity.grouped_source_estimate (n := n) p hp
  refine ⟨C,hC,PParabolic.Boundary.Internal.Necessity.dyadic_negative_time_cover,?_⟩
  intro ε hε f hf hcompact hsource j m
  apply H ε hε f hf hcompact ?_ j m
  intro R hR k
  have hh := hsource R hR k
  have ht := PParabolic.Boundary.Internal.Necessity.iteration_time_identities k
  change (∫ y, f y ∂((volume.restrict (PParabolic.euclideanBall R)).prod
    (volume.restrict (Ioo (PParabolic.Boundary.Necessity.iterationTime (k-1)) (PParabolic.Boundary.Necessity.iterationTime k))))) ≤ _
  rw [ht.1, ht.2.1, restrict_Ioo_eq_restrict_Icc]
  exact hh
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open MeasureTheory Set Filter Wiener LocalEnergy.Weak Evolution
open scoped BigOperators ENNReal Topology

private theorem forced_waiting_grouped_localized_growth {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C c₀ C₀ : ℝ, 0 < C ∧ 0 < c₀ ∧ 0 < C₀ ∧
    (∀ t : ℝ, t < 0 → ∃ j : ℤ, PParabolic.Boundary.Necessity.iterationTime j < t ∧ t ≤ PParabolic.Boundary.Necessity.iterationTime (j+1)) ∧
    ∀ (ε : ℝ) (_hε : 0 ≤ ε) (U f : PParabolic.Space n × ℝ → ℝ)
      (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
      (_hlocal : ∀ a b : ℝ, a < b → PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p Set.univ a b U G)
      (_heq : ∀ a b : ℝ, a < b → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p Set.univ a b U f G)
      (_hf : ∀ a b : ℝ, MemLp f ⊤ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (Set.univ : Set (PParabolic.Space n)) a b))
      (_hcompact : ∃ K : Set (PParabolic.Space n × ℝ), IsCompact K ∧ ∀ z, z ∉ K → f z = 0)
      (_hf0 : ∀ z, 0 ≤ f z) (_hcont : Continuous U)
      (_hbound : ∃ M : ℝ, ∀ z, |U z| ≤ M) (_hU0 : ∀ z, 0 ≤ U z)
      (_hsource : ∀ (R : ℝ), 0 < R → ∀ k : ℤ,
        (∫ y, f y ∂((volume.restrict (PParabolic.euclideanBall R)).prod
          (volume.restrict (Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime k) (-2 * PParabolic.Capacity.Necessity.dyadicTime k))))) ≤
        ε * R ^ PParabolic.Capacity.Internal.Necessity.growthNu n p.val * PParabolic.Capacity.Necessity.dyadicTime k ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val)),
      ∀ (j : ℤ) (m : ℕ), 0 < m →
        let b := PParabolic.Boundary.Necessity.iterationTime j
        let e := PParabolic.Boundary.Necessity.iterationTime (j+m)
        let T := e-b
        let F := Set.range (fun r : {r : ℝ // 0 < r} =>
          r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r.val) b e)
        let A₀ := Set.range (fun r : {r : ℝ // 0 < r} =>
          r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * ∫ x in PParabolic.euclideanBall r.val, U (x,b))
        let B := sSup A₀ + sSup F
        (2 * PParabolic.Capacity.Necessity.dyadicTime (j+m) = (2 : ℝ) ^ (-(m : ℝ)) * (2 * PParabolic.Capacity.Necessity.dyadicTime j)) ∧
        (∀ R : ℝ, 0 < R →
          (∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b e) =
          ∑ i ∈ Finset.range m, ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R)
            (PParabolic.Boundary.Necessity.iterationTime (j+i)) (PParabolic.Boundary.Necessity.iterationTime (j+(i+1)))) ∧
        BddAbove F ∧ sSup F ≤ C * ε * (2 * PParabolic.Capacity.Necessity.dyadicTime (j+m)) ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val) ∧
        (BddAbove A₀ → T * B ^ (p.val-2) ≤ c₀ →
          let A := fun t : PParabolic.FunctionSpaces.Evolution.Time b e => Set.range (fun r : {r : ℝ // 0 < r} =>
            r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * ∫ x in PParabolic.euclideanBall r.val, U (x,t.val))
          (∀ t, BddAbove (A t)) ∧ BddAbove (Set.range (fun t => sSup (A t))) ∧
          (∀ (t : PParabolic.FunctionSpaces.Evolution.Time b e) (r : {r : ℝ // 0 < r}),
            r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * ∫ x in PParabolic.euclideanBall r.val, U (x,t.val) ≤ C₀ * B) ∧
          sSup (Set.range (fun t => sSup (A t))) ≤ C₀ * B) := by
  obtain ⟨C,hC,hcover,Hgroup⟩ := PParabolic.Boundary.Internal.Necessity.forced_waiting_grouped_source (n := n) p.val hp
  obtain ⟨c₀,C₀,hc₀,hC₀,Hgrowth⟩ := PParabolic.Boundary.Internal.Necessity.localized_growth_source_target n hn p hp
  refine ⟨C,c₀,C₀,hC,hc₀,hC₀,hcover,?_⟩
  intro ε hε U f G hlocal heq hf hcompact hf0 hcont hbound hU0 hsource j m hm
  dsimp only
  have hje : (j : ℤ) < j+m := by
    have hm' : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
    omega
  have hbe : PParabolic.Boundary.Necessity.iterationTime j < PParabolic.Boundary.Necessity.iterationTime (j+m) := PParabolic.Boundary.Internal.Necessity.iteration_time_strict_mono hje
  have hg := Hgroup ε hε f hf hcompact hsource j m
  refine ⟨hg.1,hg.2.1,hg.2.2.1,hg.2.2.2,?_⟩
  intro hN hsmall
  obtain ⟨K,hK⟩ := hbound
  let M : ℝ := max K 0
  have hM : 0 ≤ M := le_max_right _ _
  have hUM : ∀ z, U z ≤ M := by
    intro z
    exact (le_abs_self (U z)).trans ((hK z).trans (le_max_left _ _))
  have hcompact' : ∃ K : Set (PParabolic.Space n × ℝ), IsCompact K ∧
      ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (Set.univ : Set (PParabolic.Space n))
        (PParabolic.Boundary.Necessity.iterationTime j) (PParabolic.Boundary.Necessity.iterationTime (j+m)), y ∉ K → f y = 0 := by
    obtain ⟨K,hK,hfK⟩ := hcompact
    exact ⟨K,hK,Filter.Eventually.of_forall hfK⟩
  exact Hgrowth (PParabolic.Boundary.Necessity.iterationTime j) (PParabolic.Boundary.Necessity.iterationTime (j+m)) M hbe hM U f G hlocal
    (heq _ _ hbe) (hf _ _) hcompact' (Filter.Eventually.of_forall hf0)
    hcont hU0 hUM hN hg.2.2.1 hsmall
end Wiener.Necessity
