/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Scaling.IntrinsicGeometry
public import PParabolic.Boundary.Necessity.RestorationTelescope
public import PParabolic.Boundary.Necessity.IterationTimeIdentities
public import PParabolic.Boundary.Necessity.RestorationCapacityMonotonicity
public import PParabolic.Boundary.Necessity.CoreRemainderCoreCapacity
public import PParabolic.Boundary.Necessity.CoreNeighborhoodCapacity
public import PParabolic.Boundary.Necessity.RestorationCoreObstacle
public import PParabolic.Boundary.Reception.CapacitaryReception
public import PParabolic.Boundary.Necessity.RemainderGrowthCapacityDisplay
public import PParabolic.Boundary.Necessity.RemainderWaitingPotentialsUse
public import PParabolic.Boundary.Necessity.RemovalBothReferenceComplete
public import PParabolic.Boundary.Necessity.StagedRemainderWaitingStatement
public import PParabolic.Boundary.Necessity.RemainderWaitingFinal
import PParabolic.Capacity.ContinuousCrossStart
import PParabolic.Boundary.Necessity.ContinuousObstacleWholeSpaceCompleteSource
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Wiener

/-- The two power identities in the restoration display. -/
private theorem restoration_intrinsic_power_identities (n : ℕ) (p b s : ℝ)
    (hp : 2 < p) (hb : 0 < b) (hs : 0 < s) :
    let ell := (n:ℝ)*(p-2)+p
    let r := (b^(p-2)*s)^(1/p)
    b * r^n = b^(ell/p)*s^((n:ℝ)/p) ∧
      (b*r^n)^(p/ell) * s^(-(n:ℝ)/ell) = b := by
  dsimp only
  let ell : ℝ := (n:ℝ)*(p-2)+p
  let r : ℝ := (b^(p-2)*s)^(1/p)
  have hp0 : 0 < p := by linarith
  have hell : 0 < ell := by dsimp [ell]; positivity
  have hbase : 0 < b^(p-2)*s := mul_pos (Real.rpow_pos_of_pos hb _) hs
  have he₁ : 1 + (p-2) * ((n:ℝ)/p) = ell/p := by
    dsimp [ell]
    field_simp
    ring
  have hmass : b * r^n = b^(ell/p)*s^((n:ℝ)/p) := by
    have hexp : (1/p)*(n:ℝ) = (n:ℝ)/p := by ring
    have he : (p-2)*((n:ℝ)/p) = ell/p-1 := by linarith [he₁]
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hbase.le,
      Real.mul_rpow (Real.rpow_nonneg hb.le _) hs.le,
      ← Real.rpow_mul hb.le, hexp, he]
    calc
      b * (b ^ (ell / p - 1) * s ^ ((n:ℝ)/p)) =
          (b ^ (1:ℝ) * b ^ (ell/p-1)) * s ^ ((n:ℝ)/p) := by rw [Real.rpow_one]; ring
      _ = b ^ ((1:ℝ) + (ell/p-1)) * s ^ ((n:ℝ)/p) := by rw [Real.rpow_add hb]
      _ = b^(ell/p)*s^((n:ℝ)/p) := by congr 2; ring
  change b * r^n = b^(ell/p)*s^((n:ℝ)/p) ∧
    (b*r^n)^(p/ell) * s^(-(n:ℝ)/ell) = b
  refine ⟨hmass, ?_⟩
  rw [hmass, Real.mul_rpow (Real.rpow_nonneg hb.le _) (Real.rpow_nonneg hs.le _),
    ← Real.rpow_mul hb.le, ← Real.rpow_mul hs.le]
  have he₂ : ell/p * (p/ell) = 1 := by field_simp
  have he₃ : (n:ℝ)/p * (p/ell) + (-(n:ℝ)/ell) = 0 := by field_simp; ring
  rw [mul_assoc, ← Real.rpow_add hs, he₂, he₃, Real.rpow_one, Real.rpow_zero, mul_one]


/-- Both displayed normalizations for the literal source intrinsic radius. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.restoration_source_radius_power_identities (n j : ℕ) (p : PParabolic.Exponent)
    (hp : 2 < p.val) (b : ℝ) (hb : 0 < b) :
    let ell := (n:ℝ)*(p.val-2)+p.val
    let s := PParabolic.intrinsicTime j
    let r := PParabolic.intrinsicRadius p j b hb
    b * r^n = b^(ell/p.val)*s^((n:ℝ)/p.val) ∧
      (b*r^n)^(p.val/ell) * s^(-(n:ℝ)/ell) = b := by
  have hs := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j b hb).1
  simpa only [PParabolic.intrinsicRadius] using
    Wiener.Necessity.restoration_intrinsic_power_identities n p.val b (PParabolic.intrinsicTime j) hp hb hs



/-- The finite restoration sum is exactly the sum of source increments. -/
private theorem restoration_source_radius_finite_sum (n N M : ℕ) (p : PParabolic.Exponent)
    (hp : 2 < p.val) (b : ℕ → ℝ) (hb : ∀ j, N ≤ j → 0 < b j) :
    (∑ k ∈ Finset.range M,
      (b (N+k) * (PParabolic.intrinsicRadius p (N+k) (b (N+k))
        (hb (N+k) (Nat.le_add_right N k))) ^ n) ^
          (p.val / ((n:ℝ)*(p.val-2)+p.val)) *
        (PParabolic.intrinsicTime (N+k)) ^ (-(n:ℝ) / ((n:ℝ)*(p.val-2)+p.val))) =
      ∑ k ∈ Finset.range M, b (N+k) := by
  apply Finset.sum_congr rfl
  intro k _hk
  exact (PParabolic.Boundary.Internal.Necessity.restoration_source_radius_power_identities n (N+k) p hp (b (N+k))
    (hb (N+k) (Nat.le_add_right N k))).2


/-- The source identities with the dyadic times used in the displayed formula. -/
private theorem restoration_dyadic_radius_power_identities (n j : ℕ) (p : PParabolic.Exponent)
    (hp : 2 < p.val) (b : ℝ) (hb : 0 < b) :
    let ell := (n:ℝ)*(p.val-2)+p.val
    let s := PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)
    let r := PParabolic.intrinsicRadius p j b hb
    b * r^n = b^(ell/p.val)*s^((n:ℝ)/p.val) ∧
      (b*r^n)^(p.val/ell) * s^(-(n:ℝ)/ell) = b := by
  have htime : PParabolic.intrinsicTime j = PParabolic.Capacity.Necessity.dyadicTime (j:ℤ) := by
    simp [PParabolic.intrinsicTime, PParabolic.Capacity.Necessity.dyadicTime]
  simpa only [htime] using PParabolic.Boundary.Internal.Necessity.restoration_source_radius_power_identities n j p hp b hb


/-- Height and domain monotonicity combine with the source inner-neighborhood
capacity bound on the same compact set. -/
private theorem restoration_inner_capacity_chain {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (d : PParabolic.CapacityDatum n)
    (h : ℝ) (hh : 0 < h) (hha : h ≤ d.height) (Cstar b r : ℝ)
    (hcore : (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) d).toReal ≤
      2 * Cstar * b * r^n) :
    (PParabolic.wholeSpaceCapacity hn ⟨p,hp⟩ d.compactSet h d.isCompact hh).toReal ≤
      (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) d).toReal ∧
    (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) d).toReal ≤ 2*Cstar*b*r^n ∧
    (PParabolic.wholeSpaceCapacity hn ⟨p,hp⟩ d.compactSet h d.isCompact hh).toReal ≤
      2*Cstar*b*r^n := by
  have hmono := (PParabolic.Boundary.Internal.Necessity.restoration_whole_height_le_finite hn p hp d h hh hha).2
  exact ⟨hmono,hcore,hmono.trans hcore⟩

end Wiener.Necessity
end

public section
noncomputable section
namespace Wiener.Necessity
open Set Filter Wiener Wiener.Capacity Wiener.Sufficiency
open scoped Topology ENNReal

/-- For each source core choose its bounded-capacity neighborhood and the
smooth added obstacle supported there. -/
private theorem restoration_source_core_obstacle {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp2 : 2 < p.val) :
    let hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val := Or.inr hp2
    let hrec := PParabolic.exists_capacitaryReception n hn p hp
    let L := Classical.choose hrec
    let Cstar := Classical.choose (Classical.choose_spec hrec)
    ∀ (T : PParabolic.IntrinsicData n p), T.scale = L → T.threshold = Cstar →
    ∀ (a h R0 : ℝ) (ha : 0 < a) (hh : 0 < h), h ≤ a →
    ∀ (j : ℕ), 1 ≤ j → ∀ (q : ℝ) (hq : 0 < q), q ≤ a →
      PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j < q →
    let r := PParabolic.intrinsicRadius p j q hq
    let s := PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)
    let d := PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j q hq
    let E := T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ Icc (-4*s) (-2*s))
    ∃ (O : Set (PParabolic.Space n × ℝ)) (hO : IsCompact O) (hOQ : O ⊆ PParabolic.Capacity.cylinder d)
      (θ : PParabolic.Space n × ℝ → ℝ),
      PParabolic.Capacity.Internal.Necessity.innerCore E r ⊆ interior O ∧
      O ⊆ PParabolic.euclideanBall (2*r) ×ˢ Icc (-9*s/2) (-3*s/2) ∧
      ContDiff ℝ (⊤ : ℕ∞) θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ O ∧
      (∀ z, 0 ≤ θ z ∧ θ z ≤ h) ∧
      (∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧ PParabolic.Capacity.Internal.Necessity.innerCore E r ⊆ V ∧ ∀ z ∈ V, θ z = h) ∧
      (∀ z ∈ tsupport θ, z.2 < -s) ∧
      let dO : PParabolic.CapacityDatum n := {d with compactSet := O, isCompact := hO, subset := hOQ}
      (PParabolic.wholeSpaceCapacity hn ⟨p,hp2⟩ O h hO hh).toReal ≤
        (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp dO).toReal ∧
      (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp dO).toReal ≤ 2*Cstar*q*r^n := by
  classical
  dsimp only
  intro T _hscale hthreshold a h R0 ha hh hha j hj q hq hqa hω
  let hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val := Or.inr hp2
  let r := PParabolic.intrinsicRadius p j q hq
  let s := PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)
  let d := PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j q hq
  let E := T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ Icc (-4*s) (-2*s))
  obtain ⟨O,hO,hOQ,_hK,hCore,_hEmpty,hband,_hfinite,hcap⟩ :=
    PParabolic.Capacity.Internal.Necessity.intrinsic_inner_neighborhood_capacity_source hn p hp T a ha j hj q hq hqa hω R0
  let dO : PParabolic.CapacityDatum n := {d with compactSet := O, isCompact := hO, subset := hOQ}
  obtain ⟨dC,_hR,_hb,_ht,_ha,hCeq,_hCcap⟩ :=
    PParabolic.Boundary.Internal.Necessity.necessity_source_core_capacity hn p hp T a R0 ha j hj q hq hqa hω
  have hcompactC : IsCompact (PParabolic.Capacity.Internal.Necessity.innerCore E r) := by
    rw [← hCeq]
    exact dC.isCompact
  have hband' : O ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Icc (-9*s/2) (-3*s/2) := by
    intro z hz
    exact ⟨mem_univ _,(hband hz).2.1.le,(hband hz).2.2.le⟩
  obtain ⟨θ,hθsmooth,hθcompact,hθsupport,hθbounds,hθnear,hθtime⟩ :=
    PParabolic.Boundary.Internal.Necessity.restoration_core_obstacle (PParabolic.Capacity.Internal.Necessity.innerCore E r) O hcompactC hCore s h (PParabolic.Capacity.Internal.Necessity.dyadicTime_pos _) hh.le hband'
  have hopen : PParabolic.Capacity.Internal.Necessity.innerCore E r ⊆ interior {z | θ z = h} := by
    intro z hz
    apply mem_interior_iff_mem_nhds.mpr
    exact (eventually_nhdsSet_iff_forall.mp hθnear) z hz
  have hmono := (PParabolic.Boundary.Internal.Necessity.restoration_whole_height_le_finite hn p hp2 dO h hh hha).2
  have hcap' : (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp dO).toReal ≤ 2 * T.threshold * q * r^n := by
    simpa only [dO,PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity] using hcap
  rw [hthreshold] at hcap'
  refine ⟨O,hO,hOQ,θ,hCore,?_,hθsmooth,hθcompact,hθsupport,hθbounds,?_,hθtime,hmono,hcap'⟩
  · intro z hz
    exact ⟨(hband hz).1,(hband hz).2.1.le,(hband hz).2.2.le⟩
  · refine ⟨interior {z | θ z = h},isOpen_interior,hopen,?_⟩
    intro z hz
    exact (interior_subset (s := {z | θ z = h})) hz

end Wiener.Necessity
end

public section
noncomputable section
namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Capacity Wiener.Sufficiency
open scoped ENNReal Topology

theorem _root_.PParabolic.Boundary.Internal.Necessity.restoration_source_core_obstacle_for_data {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp2 : 2 < p.val) :
    let hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val := Or.inr hp2
    ∀ (T : PParabolic.IntrinsicData n p),
    ∀ (a h R0 : ℝ) (ha : 0 < a) (hh : 0 < h), h ≤ a →
    ∀ (j : ℕ), 1 ≤ j → ∀ (q : ℝ) (hq : 0 < q), q ≤ a →
      PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j < q →
    let r := PParabolic.intrinsicRadius p j q hq
    let s := PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)
    let d := PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j q hq
    let E := T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ Icc (-4*s) (-2*s))
    ∃ (O : Set (PParabolic.Space n × ℝ)) (hO : IsCompact O) (hOQ : O ⊆ PParabolic.Capacity.cylinder d)
      (θ : PParabolic.Space n × ℝ → ℝ),
      PParabolic.Capacity.Internal.Necessity.innerCore E r ⊆ interior O ∧
      O ⊆ PParabolic.euclideanBall (2*r) ×ˢ Icc (-9*s/2) (-3*s/2) ∧
      ContDiff ℝ (⊤ : ℕ∞) θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ O ∧
      (∀ z, 0 ≤ θ z ∧ θ z ≤ h) ∧
      (∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧ PParabolic.Capacity.Internal.Necessity.innerCore E r ⊆ V ∧ ∀ z ∈ V, θ z = h) ∧
      (∀ z ∈ tsupport θ, z.2 < -s) ∧
      let dO : PParabolic.CapacityDatum n := {d with compactSet := O, isCompact := hO, subset := hOQ}
      (PParabolic.wholeSpaceCapacity hn ⟨p,hp2⟩ O h hO hh).toReal ≤
        (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp dO).toReal ∧
      (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp dO).toReal ≤ 2*T.threshold*q*r^n := by
  classical
  dsimp only
  intro T a h R0 ha hh hha j hj q hq hqa hω
  let hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val := Or.inr hp2
  let r := PParabolic.intrinsicRadius p j q hq
  let s := PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)
  let d := PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j q hq
  let E := T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ Icc (-4*s) (-2*s))
  obtain ⟨O,hO,hOQ,_hK,hCore,_hEmpty,hband,_hfinite,hcap⟩ :=
    PParabolic.Capacity.Internal.Necessity.intrinsic_inner_neighborhood_capacity_source hn p hp T a ha j hj q hq hqa hω R0
  let dO : PParabolic.CapacityDatum n := {d with compactSet := O, isCompact := hO, subset := hOQ}
  obtain ⟨dC,_hR,_hb,_ht,_ha,hCeq,_hCcap⟩ :=
    PParabolic.Boundary.Internal.Necessity.necessity_source_core_capacity hn p hp T a R0 ha j hj q hq hqa hω
  have hcompactC : IsCompact (PParabolic.Capacity.Internal.Necessity.innerCore E r) := by
    rw [← hCeq]
    exact dC.isCompact
  have hband' : O ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Icc (-9*s/2) (-3*s/2) := by
    intro z hz
    exact ⟨mem_univ _,(hband hz).2.1.le,(hband hz).2.2.le⟩
  obtain ⟨θ,hθsmooth,hθcompact,hθsupport,hθbounds,hθnear,hθtime⟩ :=
    PParabolic.Boundary.Internal.Necessity.restoration_core_obstacle (PParabolic.Capacity.Internal.Necessity.innerCore E r) O hcompactC hCore s h (PParabolic.Capacity.Internal.Necessity.dyadicTime_pos _) hh.le hband'
  have hopen : PParabolic.Capacity.Internal.Necessity.innerCore E r ⊆ interior {z | θ z = h} := by
    intro z hz
    apply mem_interior_iff_mem_nhds.mpr
    exact (eventually_nhdsSet_iff_forall.mp hθnear) z hz
  have hmono := (PParabolic.Boundary.Internal.Necessity.restoration_whole_height_le_finite hn p hp2 dO h hh hha).2
  have hcap' : (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp dO).toReal ≤ 2 * T.threshold * q * r^n := by
    simpa only [dO,PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity] using hcap
  refine ⟨O,hO,hOQ,θ,hCore,?_,hθsmooth,hθcompact,hθsupport,hθbounds,?_,hθtime,hmono,hcap'⟩
  · intro z hz
    exact ⟨(hband hz).1,(hband hz).2.1.le,(hband hz).2.2.le⟩
  · refine ⟨interior {z | θ z = h},isOpen_interior,hopen,?_⟩
    intro z hz
    exact (interior_subset (s := {z | θ z = h})) hz


private theorem restoration_source_remainder_obstacle {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
 :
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
      ∀ (a R₀ : ℝ) (ha : 0 < a) (_hR₀ : 0 < R₀) (j : ℕ), 1 ≤ j →
      ∀ (q : ℝ) (hq : 0 < q), q < a →
        PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < q →
        ∀ (h : ℝ), 0 < h →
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
              C * B₀ * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val)) ∧
          ∃ ψ : PParabolic.Space n × ℝ → ℝ,
            ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧
            tsupport ψ ⊆ G ∧ (∀ z, 0 ≤ ψ z ∧ ψ z ≤ h) ∧
            (∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧ F ⊆ V ∧ ∀ z ∈ V, ψ z = h) ∧
            (∀ z ∈ tsupport ψ, z.2 < -s) := by
  classical
  obtain ⟨L,Cstar,c₀,η,hL,hrec,B₀,hB,C,hC,hCpos,hdata⟩ :=
    PParabolic.Boundary.Internal.Necessity.remainder_growth_capacity_display hn p
  refine ⟨L,Cstar,c₀,η,hL,hrec,B₀,hB,C,hC,hCpos,?_⟩
  intro T hTL hTC a R₀ ha hR₀ j hj q hq hqa hω h hh
  dsimp only
  obtain ⟨G,hG,hFG,hbox,hfar,hρ,hcap,hreal⟩ :=
    hdata T hTL hTC a R₀ ha hR₀ j hj q hq hqa hω
  let s := PParabolic.intrinsicTime j
  let ρ := PParabolic.intrinsicRadius p.val j q hq
  let E := T.thetaᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*s) (-2*s))
  let F := PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ
  have hc : Continuous (fun z : PParabolic.Space n × ℝ => PParabolic.spatialLength z.1) := by
    have hx : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
      simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using
        (PParabolic.HilbertVec.ofVecL n).continuous.norm
    exact hx.comp continuous_fst
  have hclosed : IsClosed F := by
    apply (T.isOpen.isClosed_compl.inter (isClosed_closure.prod isClosed_Icc)).inter
    exact isClosed_le continuous_const hc
  have hFc : IsCompact F := hG.of_isClosed_subset hclosed (hFG.trans interior_subset)
  have hs : 0 < s := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p.val j q hq).1
  have hband : G ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Icc (-9*s/2) (-3*s/2) := by
    intro z hz
    exact ⟨mem_univ _, (hbox hz).2⟩
  obtain ⟨ψ,hψ,hψc,hψsupp,hψbound,hψone,hψtime⟩ :=
    PParabolic.Boundary.Internal.Necessity.restoration_core_obstacle F G hFc hFG s h hs hh.le hband
  have hopen : F ⊆ interior {z | ψ z = h} := by
    intro z hz
    exact mem_interior_iff_mem_nhds.mpr ((eventually_nhdsSet_iff_forall.mp hψone) z hz)
  refine ⟨G,hG,hFG,hbox,hfar,hρ,hcap,hreal,ψ,hψ,hψc,hψsupp,hψbound,⟨interior {z | ψ z = h},isOpen_interior,hopen,?_⟩,hψtime⟩
  intro z hz
  exact (interior_subset (s := {z | ψ z = h})) hz

end Wiener.Necessity
end

public section
noncomputable section
namespace Wiener.Necessity
open Set Wiener Wiener.Comparison Wiener.LocalEnergy.Degenerate
open scoped Topology

/-- The two finite maxima have whole-space potentials that agree on every
horizon with the corresponding bounded reductions. -/
private theorem restoration_finite_max_potentials {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (R₀ h : ℝ) (hR₀ : 0 < R₀) (hh : 0 ≤ h)
    (I : Finset ℕ) (s : ℕ → ℝ)
    (ψ θ : ℕ → PParabolic.Space n × ℝ → ℝ)
    (F C : ℕ → Set (PParabolic.Space n × ℝ))
    (hψ : ∀ i ∈ I, 0 < s i ∧ IsCompact (F i) ∧
      F i ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-(9/2:ℝ)*s i) (-(3/2:ℝ)*s i) ∧
      ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ tsupport (ψ i) ⊆ F i ∧
      ∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ h)
    (hθ : ∀ i ∈ I, 0 < s i ∧ IsCompact (C i) ∧
      C i ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-(9/2:ℝ)*s i) (-(3/2:ℝ)*s i) ∧
      ContDiff ℝ (⊤ : ℕ∞) (θ i) ∧ tsupport (θ i) ⊆ C i ∧
      ∀ z, 0 ≤ θ i z ∧ θ i z ≤ h) :
    let f : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψ else 0
    let g : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI θ else 0
    ∃ b t₁ t₂ : ℝ, b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < 0 ∧
    ∃ V U : PParabolic.Space n × ℝ → ℝ,
      (∀ z, z.2 ≤ b → V z = 0 ∧ U z = 0) ∧
      ∀ T : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) h b (max T t₂ + 1) + 3
        PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) h b (max T t₂ + 1) + 2 < L ∧
        ∀ z, z.2 ≤ T →
          V z = (if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) f (x,z.2)).toReal) z.1) ∧
          U z = (if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) (max f g) (x,z.2)).toReal) z.1) := by
  classical
  dsimp only
  let f : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψ else 0
  let g : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI θ else 0
  obtain ⟨hfc,_hfs,hfb,_hfdom,_hfempty,bf,af,cf,hbf,haf,hcf,hft⟩ :=
    PParabolic.Boundary.Internal.Necessity.remainder_finite_obstacle_common_cylinder R₀ h hR₀ hh I s ψ F hψ
  obtain ⟨hgc,_hgs,hgb,_hgdom,_hgempty,bg,ag,cg,hbg,hag,hcg,hgt⟩ :=
    PParabolic.Boundary.Internal.Necessity.remainder_finite_obstacle_common_cylinder R₀ h hR₀ hh I s θ C hθ
  let b := min bf bg
  let t₁ := min af ag
  let t₂ := max cf cg
  have hb₁ : b < t₁ := by dsimp [b,t₁]; exact lt_min (lt_of_le_of_lt (min_le_left _ _) hbf) (lt_of_le_of_lt (min_le_right _ _) hbg)
  have h₁₂ : t₁ ≤ t₂ := by dsimp [t₁,t₂]; exact (min_le_left _ _).trans (haf.trans (le_max_left _ _))
  have h₂ : t₂ < 0 := max_lt hcf hcg
  have htf : tsupport f ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc t₁ t₂ := by
    intro z hz
    have hz' := hft hz
    exact ⟨hz'.1,(min_le_left _ _).trans hz'.2.1,hz'.2.2.trans (le_max_left _ _)⟩
  have htg : tsupport g ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc t₁ t₂ := by
    intro z hz
    have hz' := hgt hz
    exact ⟨hz'.1,(min_le_right _ _).trans hz'.2.1,hz'.2.2.trans (le_max_right _ _)⟩
  have htmax : tsupport (max f g) ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc t₁ t₂ := by
    have h : tsupport (max f g) ⊆ tsupport f ∪ tsupport g := by
      change closure (Function.support (fun z => max (f z) (g z))) ⊆
        closure (Function.support f) ∪ closure (Function.support g)
      simpa only [closure_union] using closure_mono (Function.support_sup f g)
    exact h.trans (union_subset htf htg)
  have hbmax : ∀ z, 0 ≤ (max f g) z ∧ (max f g) z ≤ h := by
    intro z
    exact ⟨le_max_of_le_left (hfb z).1, max_le (hfb z).2 (hgb z).2⟩
  obtain ⟨V,hVzero,hVpin,_hVconv⟩ :=
    PParabolic.Boundary.Internal.Necessity.continuous_obstacle_whole_space_compact_horizon_convergence hn p (3*R₀) h b t₁ t₂
      (by positivity) hb₁ h₁₂ f hfc hfb htf
  obtain ⟨U,hUzero,hUpin,_hUconv⟩ :=
    PParabolic.Boundary.Internal.Necessity.continuous_obstacle_whole_space_compact_horizon_convergence hn p (3*R₀) h b t₁ t₂
      (by positivity) hb₁ h₁₂ (max f g) (hfc.max hgc) hbmax htmax
  refine ⟨b,t₁,t₂,hb₁,h₁₂,h₂,V,U,?_,?_⟩
  · intro z hz
    exact ⟨hVzero z hz,hUzero z hz⟩
  · intro T
    refine ⟨(hVpin T).1,?_⟩
    intro z hz
    exact ⟨(hVpin T).2 z hz,(hUpin T).2 z hz⟩
/-- The maximum used for U is exactly the finite maximum of the paired obstacles. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.restoration_paired_max_identity {α : Type*} (I : Finset ℕ)
    (hI : I.Nonempty) (f g : ℕ → α → ℝ) :
    max (I.sup' hI f) (I.sup' hI g) = I.sup' hI (fun i => max (f i) (g i)) := by
  funext z
  change max ((I.sup' hI f) z) ((I.sup' hI g) z) = (I.sup' hI (fun i => max (f i) (g i))) z
  simp only [Finset.sup'_apply, Pi.sup_apply]
  apply le_antisymm
  · apply max_le
    · apply (Finset.sup'_le_iff hI _).2
      intro i hi
      exact (le_max_left (f i z) (g i z)).trans (Finset.le_sup' (fun i => max (f i z) (g i z)) hi)
    · apply (Finset.sup'_le_iff hI _).2
      intro i hi
      exact (le_max_right (f i z) (g i z)).trans (Finset.le_sup' (fun i => max (f i z) (g i z)) hi)
  · apply (Finset.sup'_le_iff hI _).2
    intro i hi
    exact max_le (le_trans (Finset.le_sup' (fun i => f i z) hi) (le_max_left _ _))
      (le_trans (Finset.le_sup' (fun i => g i z) hi) (le_max_right _ _))

end Wiener.Necessity
end

public section
noncomputable section
namespace Wiener.Necessity
open Set Wiener

/-- A finite collection of the source core and remainder neighborhoods
fits in one ball, with the source time bands preserved. -/
private theorem restoration_finite_source_common_ball {n : ℕ} (I : Finset ℕ)
    (R₀ : ℝ) (hR₀ : 0 < R₀) (r s : ℕ → ℝ)
    (O F : ℕ → Set (PParabolic.Space n × ℝ))
    (hO : ∀ i ∈ I, O i ⊆ PParabolic.euclideanBall (2 * r i) ×ˢ
      Icc (-(9/2:ℝ)*s i) (-(3/2:ℝ)*s i))
    (hF : ∀ i ∈ I, F i ⊆ PParabolic.euclideanBall (3 * R₀) ×ˢ
      Icc (-(9/2:ℝ)*s i) (-(3/2:ℝ)*s i)) :
    ∃ R : ℝ, R₀ < R ∧ ∀ i ∈ I,
      O i ⊆ PParabolic.euclideanBall (3*R) ×ˢ Icc (-(9/2:ℝ)*s i) (-(3/2:ℝ)*s i) ∧
      F i ⊆ PParabolic.euclideanBall (3*R) ×ˢ Icc (-(9/2:ℝ)*s i) (-(3/2:ℝ)*s i) := by
  let S : ℝ := ∑ i ∈ I, |r i|
  let R : ℝ := R₀ + S + 1
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hR : R₀ < R := by dsimp [R]; linarith
  refine ⟨R,hR,?_⟩
  intro i hi
  have hr : |r i| ≤ S := by
    dsimp [S]
    exact Finset.single_le_sum (fun j _ => abs_nonneg (r j)) hi
  have hrR : 2*r i < 3*R := by
    have hri := le_abs_self (r i)
    dsimp [R]
    linarith
  have hRlt : 3*R₀ < 3*R := by linarith
  constructor
  · intro z hz
    obtain ⟨hx,ht⟩ := hO i hi hz
    exact ⟨lt_trans hx hrR,ht⟩
  · intro z hz
    obtain ⟨hx,ht⟩ := hF i hi hz
    exact ⟨lt_trans hx hRlt,ht⟩
end Wiener.Necessity
end

public section
noncomputable section
namespace Wiener.Necessity
open Set Wiener Wiener.Comparison Wiener.LocalEnergy.Degenerate
open scoped Topology

/-- Finite source-band obstacle families have both whole-space reductions in
one ball, with each reduction identified on every horizon. -/
private theorem restoration_source_band_potentials {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (R₀ h : ℝ) (hR₀ : 0 < R₀) (hh : 0 ≤ h)
    (I : Finset ℕ) (r s : ℕ → ℝ)
    (ψ θ : ℕ → PParabolic.Space n × ℝ → ℝ) (F O : ℕ → Set (PParabolic.Space n × ℝ))
    (hψ : ∀ i ∈ I, 0 < s i ∧ IsCompact (F i) ∧
      F i ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-(9/2:ℝ)*s i) (-(3/2:ℝ)*s i) ∧
      ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ tsupport (ψ i) ⊆ F i ∧
      ∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ h)
    (hθ : ∀ i ∈ I, 0 < s i ∧ IsCompact (O i) ∧
      O i ⊆ PParabolic.euclideanBall (2*r i) ×ˢ Icc (-(9/2:ℝ)*s i) (-(3/2:ℝ)*s i) ∧
      ContDiff ℝ (⊤ : ℕ∞) (θ i) ∧ tsupport (θ i) ⊆ O i ∧
      ∀ z, 0 ≤ θ i z ∧ θ i z ≤ h) :
    let f : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψ else 0
    let g : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI θ else 0
    ∃ R : ℝ, R₀ < R ∧ ∃ b t₁ t₂ : ℝ, b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < 0 ∧
    ∃ V U : PParabolic.Space n × ℝ → ℝ,
      (∀ z, z.2 ≤ b → V z = 0 ∧ U z = 0) ∧
      ∀ T : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R) h b (max T t₂ + 1) + 3
        PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R) h b (max T t₂ + 1) + 2 < L ∧
        ∀ z, z.2 ≤ T →
          V z = (if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) f (x,z.2)).toReal) z.1) ∧
          U z = (if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) (max f g) (x,z.2)).toReal) z.1) := by
  classical
  dsimp only
  obtain ⟨R,hR,hband⟩ := restoration_finite_source_common_ball I R₀ hR₀ r s O F
    (fun i hi => (hθ i hi).2.2.1) (fun i hi => (hψ i hi).2.2.1)
  have hRpos : 0 < R := hR₀.trans hR
  have hf : ∀ i ∈ I, 0 < s i ∧ IsCompact (F i) ∧
      F i ⊆ PParabolic.euclideanBall (3*R) ×ˢ Icc (-(9/2:ℝ)*s i) (-(3/2:ℝ)*s i) ∧
      ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ tsupport (ψ i) ⊆ F i ∧
      ∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ h := by
    intro i hi
    exact ⟨(hψ i hi).1,(hψ i hi).2.1,(hband i hi).2,(hψ i hi).2.2.2⟩
  have hg : ∀ i ∈ I, 0 < s i ∧ IsCompact (O i) ∧
      O i ⊆ PParabolic.euclideanBall (3*R) ×ˢ Icc (-(9/2:ℝ)*s i) (-(3/2:ℝ)*s i) ∧
      ContDiff ℝ (⊤ : ℕ∞) (θ i) ∧ tsupport (θ i) ⊆ O i ∧
      ∀ z, 0 ≤ θ i z ∧ θ i z ≤ h := by
    intro i hi
    exact ⟨(hθ i hi).1,(hθ i hi).2.1,(hband i hi).1,(hθ i hi).2.2.2⟩
  exact ⟨R,hR,restoration_finite_max_potentials hn p R h hRpos hh I s ψ θ F O hf hg⟩
end Wiener.Necessity
end

public section
noncomputable section
namespace Wiener.Necessity
open Set Wiener Wiener.Sufficiency
open scoped ENNReal Topology

/-- Assuming the waiting-time statement `hW`, the fixed source scale is selected
from its growth-neighborhood estimate. -/
@[expose] def _root_.PParabolic.Boundary.Necessity.upperMainGrowthScale {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (hW : PParabolic.Boundary.Internal.Necessity.RemainderWaitingStatement hn p) : ℝ :=
  Classical.choose (hW)

/-- Assuming the waiting-time statement `hW`, this is its fixed reception
threshold. -/
@[expose] def _root_.PParabolic.Boundary.Necessity.upperMainGrowthThreshold {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (hW : PParabolic.Boundary.Internal.Necessity.RemainderWaitingStatement hn p) : ℝ :=
  Classical.choose (Classical.choose_spec (hW))

/-- Assuming the waiting-time statement `hW`, this is the product `C B₀` in
the outer-neighborhood growth estimate. -/
@[expose] def _root_.PParabolic.Boundary.Internal.Necessity.upperMainSourceGrowthCoefficient {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (hW : PParabolic.Boundary.Internal.Necessity.RemainderWaitingStatement hn p) : ℝ :=
  let h₁ := hW
  let h₂ := Classical.choose_spec h₁
  let h₃ := Classical.choose_spec h₂
  let h₄ := Classical.choose_spec h₃
  let h₅ := Classical.choose_spec h₄
  let h₆ := Classical.choose_spec h₅
  let h₇ := h₆.2
  let B₀ := Classical.choose h₇
  let h₈ := (Classical.choose_spec h₇).2
  let C := Classical.choose h₈
  C * B₀


end Wiener.Necessity
end

public section
noncomputable section
namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Capacity Wiener.Sufficiency
open scoped ENNReal Topology

/-- Assuming the waiting-time statement `hW`, the two source cutoffs use the
same reception constants. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.upper_main_source_cutoff_pair {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (hW : PParabolic.Boundary.Internal.Necessity.RemainderWaitingStatement hn p) :
  ∀ (T : PParabolic.IntrinsicData n p.val), T.scale = PParabolic.Boundary.Necessity.upperMainGrowthScale hn p hW → T.threshold = PParabolic.Boundary.Necessity.upperMainGrowthThreshold hn p hW →
  ∀ (a h R₀ : ℝ) (ha : 0 < a) (hh : 0 < h), h ≤ a → 0 < R₀ →
  ∀ (j : ℕ), 1 ≤ j → ∀ (q : ℝ) (hq : 0 < q), q < a →
    PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < q →
  let r := PParabolic.intrinsicRadius p.val j q hq
  let t := PParabolic.intrinsicTime j
  let E := T.thetaᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*t) (-2*t))
  let F := PParabolic.Capacity.Internal.Necessity.outerRemainder E r
  let K := PParabolic.Capacity.Internal.Necessity.innerCore E r
  let d := PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j q hq
  ∃ (G O : Set (PParabolic.Space n × ℝ)) (ψ θ : PParabolic.Space n × ℝ → ℝ)
    (hG : IsCompact G) (hO : IsCompact O) (hOQ : O ⊆ PParabolic.Capacity.cylinder d),
    F ⊆ interior G ∧ K ⊆ interior O ∧
    G ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-9*t/2) (-3*t/2) ∧
    O ⊆ PParabolic.euclideanBall (2*r) ×ˢ Icc (-9*t/2) (-3*t/2) ∧
    (∃ e : ℝ, 0 < e ∧ ∀ z ∈ G, e ≤ PParabolic.spatialLength z.1) ∧
    ContDiff ℝ (⊤ : ℕ∞) ψ ∧ ContDiff ℝ (⊤ : ℕ∞) θ ∧
    HasCompactSupport ψ ∧ HasCompactSupport θ ∧
    tsupport ψ ⊆ G ∧ tsupport θ ⊆ O ∧
    (∀ z, 0 ≤ ψ z ∧ ψ z ≤ h) ∧ (∀ z, 0 ≤ θ z ∧ θ z ≤ h) ∧
    (∃ V, IsOpen V ∧ F ⊆ V ∧ EqOn ψ (fun _ => h) V) ∧
    (∃ V, IsOpen V ∧ K ⊆ V ∧ EqOn θ (fun _ => h) V) ∧
    (∀ z ∈ tsupport θ, z.2 < -t) ∧
    (∀ R : ℝ, 0 < R →
      PParabolic.wholeSpaceCapacity hn p (G ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
        (hG.inter_right (isClosed_closure.prod isClosed_univ)) ha ≤
      ENNReal.ofReal (PParabolic.Boundary.Internal.Necessity.upperMainSourceGrowthCoefficient hn p hW*R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val)*t^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val))) ∧
    let dO : PParabolic.CapacityDatum n := {d with compactSet := O, isCompact := hO, subset := hOQ}
    (PParabolic.wholeSpaceCapacity hn p O h hO hh).toReal ≤
      (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p.val (Or.inr p.property) dO).toReal ∧
    (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p.val (Or.inr p.property) dO).toReal ≤ 2*PParabolic.Boundary.Necessity.upperMainGrowthThreshold hn p hW*q*r^n := by
  classical
  dsimp only
  intro T hTL hTC a h R₀ ha hh hha hR₀ j hj q hq hqa hω
  let h₁ := hW
  let h₂ := Classical.choose_spec h₁
  let h₃ := Classical.choose_spec h₂
  let h₄ := Classical.choose_spec h₃
  let h₅ := Classical.choose_spec h₄
  let h₆ := Classical.choose_spec h₅
  let h₇ := h₆.2
  let h₈ := (Classical.choose_spec h₇).2
  have hdata := (Classical.choose_spec h₈).2.2.1
  obtain ⟨G,hG,hFG,hGbox,hfar,hrhalf,hcap,_hreal⟩ :=
    hdata T hTL hTC a R₀ ha hR₀ j hj q hq hqa hω
  let r := PParabolic.intrinsicRadius p.val j q hq
  let t := PParabolic.intrinsicTime j
  let E := T.thetaᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*t) (-2*t))
  let F := PParabolic.Capacity.Internal.Necessity.outerRemainder E r
  have hc : Continuous (fun z : PParabolic.Space n × ℝ => PParabolic.spatialLength z.1) := by
    have hx : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
      simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using
        (PParabolic.HilbertVec.ofVecL n).continuous.norm
    exact hx.comp continuous_fst
  have hFc : IsCompact F := hG.of_isClosed_subset
    ((T.isOpen.isClosed_compl.inter (isClosed_closure.prod isClosed_Icc)).inter
      (isClosed_le continuous_const hc)) (hFG.trans interior_subset)
  have ht : 0 < t := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p.val j q hq).1
  obtain ⟨ψ,hψ,hψc,hψs,hψb,hψone,_hψtime⟩ :=
    PParabolic.Boundary.Internal.Necessity.restoration_core_obstacle F G hFc hFG t h ht hh.le
      (fun z hz => ⟨mem_univ _,(hGbox hz).2⟩)
  have hψnear : ∃ V, IsOpen V ∧ F ⊆ V ∧ EqOn ψ (fun _ => h) V := by
    refine ⟨interior {z | ψ z = h},isOpen_interior,?_,?_⟩
    · intro z hz
      exact mem_interior_iff_mem_nhds.mpr ((eventually_nhdsSet_iff_forall.mp hψone) z hz)
    · intro z hz
      exact (interior_subset (s := {z | ψ z = h})) hz
  obtain ⟨O,hO,hOQ,θ,hKO,hObox,hθ,hθc,hθs,hθb,hθnear,hθtime,hmono,hcore⟩ :=
    PParabolic.Boundary.Internal.Necessity.restoration_source_core_obstacle_for_data hn p.val p.property T a h R₀ ha hh hha j hj q hq hqa.le hω
  have hball : closure (PParabolic.euclideanBall (n := n) R₀) = {x | PParabolic.spatialLength x ≤ R₀} :=
    PParabolic.Capacity.Internal.Capacity.closure_euclideanBall_source R₀ hR₀
  have htime : PParabolic.intrinsicTime j = PParabolic.Capacity.Necessity.dyadicTime (j : ℤ) := by simp [PParabolic.intrinsicTime,PParabolic.Capacity.Necessity.dyadicTime]
  refine ⟨G,O,ψ,θ,hG,hO,hOQ,hFG,?_,hGbox,?_,⟨r/2,hrhalf,hfar⟩,hψ,hθ,hψc,hθc,hψs,hθs,hψb,hθb,hψnear,?_,?_,hcap,hmono,?_⟩
  · simpa only [E,r,t,hball,htime] using hKO
  · simpa only [r,t,htime] using hObox
  · simpa only [E,r,t,hball,htime,Set.EqOn] using hθnear
  · simpa only [t,htime] using hθtime
  · simpa only [hTC] using hcore
end Wiener.Necessity
end

public section
noncomputable section
namespace Wiener.Necessity
open Set Wiener Wiener.Comparison Wiener.LocalEnergy.Degenerate
open scoped Topology
private theorem restoration_finite_max_potentials_with_support {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (R₀ h : ℝ) (hR₀ : 0 < R₀) (hh : 0 ≤ h)
    (I : Finset ℕ) (s : ℕ → ℝ)
    (ψ θ : ℕ → PParabolic.Space n × ℝ → ℝ)
    (F C : ℕ → Set (PParabolic.Space n × ℝ))
    (hψ : ∀ i ∈ I, 0 < s i ∧ IsCompact (F i) ∧
      F i ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-(9/2:ℝ)*s i) (-(3/2:ℝ)*s i) ∧
      ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ tsupport (ψ i) ⊆ F i ∧
      ∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ h)
    (hθ : ∀ i ∈ I, 0 < s i ∧ IsCompact (C i) ∧
      C i ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-(9/2:ℝ)*s i) (-(3/2:ℝ)*s i) ∧
      ContDiff ℝ (⊤ : ℕ∞) (θ i) ∧ tsupport (θ i) ⊆ C i ∧
      ∀ z, 0 ≤ θ i z ∧ θ i z ≤ h) :
    let f : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψ else 0
    let g : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI θ else 0
    ∃ b t₁ t₂ : ℝ, b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < 0 ∧
    tsupport f ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc t₁ t₂ ∧
    tsupport g ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc t₁ t₂ ∧
    ∃ V U : PParabolic.Space n × ℝ → ℝ,
      (∀ z, z.2 ≤ b → V z = 0 ∧ U z = 0) ∧
      ∀ T : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) h b (max T t₂ + 1) + 3
        PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R₀) h b (max T t₂ + 1) + 2 < L ∧
        ∀ z, z.2 ≤ T →
          V z = (if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) f (x,z.2)).toReal) z.1) ∧
          U z = (if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) (max f g) (x,z.2)).toReal) z.1) := by
  classical
  dsimp only
  let f : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψ else 0
  let g : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI θ else 0
  obtain ⟨hfc,_hfs,hfb,_hfdom,_hfempty,bf,af,cf,hbf,haf,hcf,hft⟩ :=
    PParabolic.Boundary.Internal.Necessity.remainder_finite_obstacle_common_cylinder R₀ h hR₀ hh I s ψ F hψ
  obtain ⟨hgc,_hgs,hgb,_hgdom,_hgempty,bg,ag,cg,hbg,hag,hcg,hgt⟩ :=
    PParabolic.Boundary.Internal.Necessity.remainder_finite_obstacle_common_cylinder R₀ h hR₀ hh I s θ C hθ
  let b := min bf bg
  let t₁ := min af ag
  let t₂ := max cf cg
  have hb₁ : b < t₁ := by dsimp [b,t₁]; exact lt_min (lt_of_le_of_lt (min_le_left _ _) hbf) (lt_of_le_of_lt (min_le_right _ _) hbg)
  have h₁₂ : t₁ ≤ t₂ := by dsimp [t₁,t₂]; exact (min_le_left _ _).trans (haf.trans (le_max_left _ _))
  have h₂ : t₂ < 0 := max_lt hcf hcg
  have htf : tsupport f ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc t₁ t₂ := by
    intro z hz
    have hz' := hft hz
    exact ⟨hz'.1,(min_le_left _ _).trans hz'.2.1,hz'.2.2.trans (le_max_left _ _)⟩
  have htg : tsupport g ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc t₁ t₂ := by
    intro z hz
    have hz' := hgt hz
    exact ⟨hz'.1,(min_le_right _ _).trans hz'.2.1,hz'.2.2.trans (le_max_right _ _)⟩
  have htmax : tsupport (max f g) ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc t₁ t₂ := by
    have h : tsupport (max f g) ⊆ tsupport f ∪ tsupport g := by
      change closure (Function.support (fun z => max (f z) (g z))) ⊆
        closure (Function.support f) ∪ closure (Function.support g)
      simpa only [closure_union] using closure_mono (Function.support_sup f g)
    exact h.trans (union_subset htf htg)
  have hbmax : ∀ z, 0 ≤ (max f g) z ∧ (max f g) z ≤ h := by
    intro z
    exact ⟨le_max_of_le_left (hfb z).1, max_le (hfb z).2 (hgb z).2⟩
  obtain ⟨V,hVzero,hVpin,_hVconv⟩ :=
    PParabolic.Boundary.Internal.Necessity.continuous_obstacle_whole_space_compact_horizon_convergence hn p (3*R₀) h b t₁ t₂
      (by positivity) hb₁ h₁₂ f hfc hfb htf
  obtain ⟨U,hUzero,hUpin,_hUconv⟩ :=
    PParabolic.Boundary.Internal.Necessity.continuous_obstacle_whole_space_compact_horizon_convergence hn p (3*R₀) h b t₁ t₂
      (by positivity) hb₁ h₁₂ (max f g) (hfc.max hgc) hbmax htmax
  refine ⟨b,t₁,t₂,hb₁,h₁₂,h₂,htf,htg,V,U,?_,?_⟩
  · intro z hz
    exact ⟨hVzero z hz,hUzero z hz⟩
  · intro T
    refine ⟨(hVpin T).1,?_⟩
    intro z hz
    exact ⟨(hVpin T).2 z hz,(hUpin T).2 z hz⟩


theorem _root_.PParabolic.Boundary.Internal.Necessity.restoration_source_band_potentials_with_support {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (R₀ h : ℝ) (hR₀ : 0 < R₀) (hh : 0 ≤ h)
    (I : Finset ℕ) (r s : ℕ → ℝ)
    (ψ θ : ℕ → PParabolic.Space n × ℝ → ℝ) (F O : ℕ → Set (PParabolic.Space n × ℝ))
    (hψ : ∀ i ∈ I, 0 < s i ∧ IsCompact (F i) ∧
      F i ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-(9/2:ℝ)*s i) (-(3/2:ℝ)*s i) ∧
      ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ tsupport (ψ i) ⊆ F i ∧
      ∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ h)
    (hθ : ∀ i ∈ I, 0 < s i ∧ IsCompact (O i) ∧
      O i ⊆ PParabolic.euclideanBall (2*r i) ×ˢ Icc (-(9/2:ℝ)*s i) (-(3/2:ℝ)*s i) ∧
      ContDiff ℝ (⊤ : ℕ∞) (θ i) ∧ tsupport (θ i) ⊆ O i ∧
      ∀ z, 0 ≤ θ i z ∧ θ i z ≤ h) :
    let f : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψ else 0
    let g : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI θ else 0
    ∃ R : ℝ, R₀ < R ∧ ∃ b t₁ t₂ : ℝ, b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < 0 ∧
    tsupport f ⊆ PParabolic.euclideanBall (3*R) ×ˢ Icc t₁ t₂ ∧
    tsupport g ⊆ PParabolic.euclideanBall (3*R) ×ˢ Icc t₁ t₂ ∧
    ∃ V U : PParabolic.Space n × ℝ → ℝ,
      (∀ z, z.2 ≤ b → V z = 0 ∧ U z = 0) ∧
      ∀ T : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R) h b (max T t₂ + 1) + 3
        PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R) h b (max T t₂ + 1) + 2 < L ∧
        ∀ z, z.2 ≤ T →
          V z = (if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) f (x,z.2)).toReal) z.1) ∧
          U z = (if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) (max f g) (x,z.2)).toReal) z.1) := by
  classical
  dsimp only
  obtain ⟨R,hR,hband⟩ := Wiener.Necessity.restoration_finite_source_common_ball I R₀ hR₀ r s O F
    (fun i hi => (hθ i hi).2.2.1) (fun i hi => (hψ i hi).2.2.1)
  have hRpos : 0 < R := hR₀.trans hR
  have hf : ∀ i ∈ I, 0 < s i ∧ IsCompact (F i) ∧
      F i ⊆ PParabolic.euclideanBall (3*R) ×ˢ Icc (-(9/2:ℝ)*s i) (-(3/2:ℝ)*s i) ∧
      ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ tsupport (ψ i) ⊆ F i ∧
      ∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ h := by
    intro i hi
    exact ⟨(hψ i hi).1,(hψ i hi).2.1,(hband i hi).2,(hψ i hi).2.2.2⟩
  have hg : ∀ i ∈ I, 0 < s i ∧ IsCompact (O i) ∧
      O i ⊆ PParabolic.euclideanBall (3*R) ×ˢ Icc (-(9/2:ℝ)*s i) (-(3/2:ℝ)*s i) ∧
      ContDiff ℝ (⊤ : ℕ∞) (θ i) ∧ tsupport (θ i) ⊆ O i ∧
      ∀ z, 0 ≤ θ i z ∧ θ i z ≤ h := by
    intro i hi
    exact ⟨(hθ i hi).1,(hθ i hi).2.1,(hband i hi).1,(hθ i hi).2.2.2⟩
  exact ⟨R,hR,Wiener.Necessity.restoration_finite_max_potentials_with_support hn p R h hRpos hh I s ψ θ F O hf hg⟩
end Wiener.Necessity
end

public section
noncomputable section
namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Capacity Wiener.Sufficiency
open Wiener.Comparison Wiener.LocalEnergy.Degenerate
open scoped ENNReal Topology

end Wiener.Necessity
end

public section
noncomputable section
namespace Wiener.Necessity
open Set Wiener Wiener.Comparison Wiener.LocalEnergy.Degenerate
open scoped Topology

/-- On a stabilized horizon the zero-extended reduction agrees in every larger ball. -/
private theorem restoration_stabilized_reduction_indicator {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (R L L' a b t₁ t₂ H : ℝ) (hR : 0 < R) (hbt : b < t₁)
    (htt : t₁ ≤ t₂) (htH : t₂ < H)
    (hL : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b H + 2 < L) (hLL : L ≤ L')
    (ψ : PParabolic.Space n × ℝ → ℝ) (hc : Continuous ψ)
    (hb : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (hs : tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂) :
    ∀ t ∈ Ioo b H,
      (PParabolic.euclideanBall L).indicator (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,t)).toReal) =
      (PParabolic.euclideanBall L').indicator (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L' b) ψ (x,t)).toReal) := by
  obtain ⟨_,_,_,_,_,U,V,_,_,_,_,_,_,_,_,_,_,hU,hV,_,_,_,hUV⟩ :=
    PParabolic.Capacity.Internal.Necessity.whole_space_stabilization_limit_step_source hn p R L L' a b t₁ t₂ H
      hR hbt htt htH hL hLL ψ hc hb hs
  intro t ht
  have heU : (PParabolic.euclideanBall L).indicator (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,t)).toReal) =
      (PParabolic.euclideanBall L).indicator (fun x => U (x,t)) := by
    apply indicator_congr
    intro x hx
    change (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,t)).toReal = U (x,t)
    rw [(hU (x,t) ⟨hx,ht.1,ht.2.le⟩).1]
    exact EReal.toReal_coe _
  have heV : (PParabolic.euclideanBall L').indicator (fun x => V (x,t)) =
      (PParabolic.euclideanBall L').indicator (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L' b) ψ (x,t)).toReal) := by
    apply indicator_congr
    intro x hx
    change V (x,t) = (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L' b) ψ (x,t)).toReal
    rw [(hV (x,t) ⟨hx,ht.1,ht.2.le⟩).1]
    exact (EReal.toReal_coe _).symm
  exact heU.trans ((hUV t ⟨ht.1.le,ht.2.le⟩).trans heV)

/-- The finite-cylinder reduction identifies the same source obstacle
independently of its containing support ball and compact time band. -/
private theorem restoration_whole_space_pin_unique {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (a b : ℝ)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hc : Continuous ψ)
    (hb : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (R₁ t₁ t₂ R₂ s₁ s₂ : ℝ) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hbt : b < t₁) (htt : t₁ ≤ t₂) (hbs : b < s₁) (hss : s₁ ≤ s₂)
    (hs₁ : tsupport ψ ⊆ PParabolic.euclideanBall R₁ ×ˢ Icc t₁ t₂)
    (hs₂ : tsupport ψ ⊆ PParabolic.euclideanBall R₂ ×ˢ Icc s₁ s₂)
    (U V : PParabolic.Space n × ℝ → ℝ)
    (hU : ∀ T : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R₁ a b (max T t₂ + 1) + 3
      ∀ z, z.2 ≤ T → U z = if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
        (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,z.2)).toReal) z.1)
    (hV : ∀ T : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R₂ a b (max T s₂ + 1) + 3
      ∀ z, z.2 ≤ T → V z = if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
        (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,z.2)).toReal) z.1) : U = V := by
  funext z
  have hu := hU z.2 z le_rfl
  have hv := hV z.2 z le_rfl
  by_cases hz : z.2 ≤ b
  · simp only [hz,if_true] at hu hv
    exact hu.trans hv.symm
  · have hzb : b < z.2 := lt_of_not_ge hz
    let H₁ := max z.2 t₂ + 1
    let H₂ := max z.2 s₂ + 1
    let L₁ := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R₁ a b H₁ + 3
    let L₂ := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R₂ a b H₂ + 3
    let L := max L₁ L₂
    have hz₁ : z.2 < H₁ := by dsimp [H₁]; linarith [le_max_left z.2 t₂]
    have hz₂ : z.2 < H₂ := by dsimp [H₂]; linarith [le_max_left z.2 s₂]
    have htH : t₂ < H₁ := by dsimp [H₁]; linarith [le_max_right z.2 t₂]
    have hsH : s₂ < H₂ := by dsimp [H₂]; linarith [le_max_right z.2 s₂]
    have he₁ := restoration_stabilized_reduction_indicator hn p R₁ L₁ L a b t₁ t₂ H₁ hR₁ hbt htt htH
      (by dsimp [L₁]; linarith) (le_max_left _ _) ψ hc hb hs₁ z.2 ⟨hzb,hz₁⟩
    have he₂ := restoration_stabilized_reduction_indicator hn p R₂ L₂ L a b s₁ s₂ H₂ hR₂ hbs hss hsH
      (by dsimp [L₂]; linarith) (le_max_right _ _) ψ hc hb hs₂ z.2 ⟨hzb,hz₂⟩
    rw [if_neg hz] at hu hv
    exact hu.trans ((congrFun (he₁.trans he₂.symm) z.1).trans hv.symm)
end Wiener.Necessity
end

public section
noncomputable section
namespace Wiener.Necessity
open Set Wiener Wiener.Capacity Wiener.Comparison Wiener.LocalEnergy.Degenerate
open scoped Topology ENNReal

/-- Assuming `P` and `Q` agree with the finite-cylinder reductions (`_hP` and
`_hQ`), a removal estimate holds for their continuous potentials with a
constant chosen independently of the retained and added obstacles. -/
private theorem restoration_pinned_removal_at_origin {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (a b R t₁ t₂ tstar : ℝ) (ha : 0 < a) (_hR : 0 < R)
      (_hbt : b < t₁) (_htt : t₁ ≤ t₂) (_ht0 : t₂ < 0) (_hst : tstar < 0)
      (ψ φ P Q : PParabolic.Space n × ℝ → ℝ)
      (_hcψ : Continuous ψ) (_hcφ : Continuous φ)
      (_hcompactψ : HasCompactSupport ψ) (hcompactφ : HasCompactSupport φ)
      (_hbψ : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a) (_hbφ : ∀ z, 0 ≤ φ z ∧ φ z ≤ a)
      (_hsψ : tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂)
      (_hsφ : tsupport φ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂)
      (_hend : ∀ z, tstar < z.2 → φ z = 0)
      (_hP : ∀ T : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b (max T t₂ + 1) + 3
        ∀ z, z.2 ≤ T → P z = if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
          (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,z.2)).toReal) z.1)
      (_hQ : ∀ T : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b (max T t₂ + 1) + 3
        ∀ z, z.2 ≤ T → Q z = if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
          (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) (max ψ φ) (x,z.2)).toReal) z.1),
      0 ≤ Q (0,0)-P (0,0) ∧
      Q (0,0)-P (0,0) ≤ C*(PParabolic.wholeSpaceCapacity hn p (tsupport φ) a hcompactφ ha).toReal^
        (p.val.val/((n:ℝ)*(p.val.val-2)+p.val.val)) *
        (-tstar)^(-(n:ℝ)/((n:ℝ)*(p.val.val-2)+p.val.val)) := by
  obtain ⟨C,hC,_hcompactball,_hcompactwhole,_hcontinuousball,hcontinuouswhole⟩ :=
    PParabolic.capacitaryPotential_union_sub_le hn p.val p.property
  refine ⟨C,hC,?_⟩
  intro a b R t₁ t₂ tstar ha hR hbt htt ht0 hst ψ φ P Q hcψ hcφ hcompactψ hcompactφ hbψ hbφ hsψ hsφ hend hP hQ
  have hb0 : b < 0 := hbt.trans_le htt |>.trans ht0
  have hsψb : tsupport ψ ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b := by
    intro z hz
    exact ⟨mem_univ _,hbt.trans_le (hsψ hz).2.1⟩
  have hsφb : tsupport φ ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b := by
    intro z hz
    exact ⟨mem_univ _,hbt.trans_le (hsφ hz).2.1⟩
  obtain ⟨S,R',s₁,s₂,_hS,hR',hbs,hss,_hsS,hsψ',hsφ',P',Q',_hzero,hpin,hbound,_hmass⟩ :=
    hcontinuouswhole b 0 a tstar hb0 ha ψ φ hcψ hcφ hcompactψ hcompactφ hsψb hsφb hbψ hbφ hend
  have hPeq := restoration_whole_space_pin_unique hn p a b ψ hcψ hbψ
    R t₁ t₂ R' s₁ s₂ hR hR' hbt htt hbs hss hsψ hsψ' P P'
    hP (fun H z hz => (hpin H z hz).1)
  have hmaxbounds : ∀ z, 0 ≤ (max ψ φ) z ∧ (max ψ φ) z ≤ a := by
    intro z
    exact ⟨le_max_of_le_left (hbψ z).1,max_le (hbψ z).2 (hbφ z).2⟩
  have hsmax : tsupport (max ψ φ) ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ := by
    apply Subset.trans ?_ (union_subset hsψ hsφ)
    change closure (Function.support (fun z => max (ψ z) (φ z))) ⊆
      closure (Function.support ψ) ∪ closure (Function.support φ)
    simpa only [closure_union] using closure_mono (Function.support_sup ψ φ)
  have hsmax' : tsupport (max ψ φ) ⊆ PParabolic.euclideanBall R' ×ˢ Icc s₁ s₂ := by
    apply Subset.trans ?_ (union_subset hsψ' hsφ')
    change closure (Function.support (fun z => max (ψ z) (φ z))) ⊆
      closure (Function.support ψ) ∪ closure (Function.support φ)
    simpa only [closure_union] using closure_mono (Function.support_sup ψ φ)
  have hQeq := restoration_whole_space_pin_unique hn p a b (max ψ φ) (hcψ.max hcφ) hmaxbounds
    R t₁ t₂ R' s₁ s₂ hR hR' hbt htt hbs hss hsmax hsmax' Q Q'
    hQ (fun H z hz => (hpin H z hz).2)
  have h := hbound (0,0) hst
  rw [← hPeq,← hQeq] at h
  exact ⟨h.1,by simpa only [zero_sub] using h.2.trans (min_le_right _ _)⟩
end Wiener.Necessity
end

public section
noncomputable section
namespace Wiener.Necessity
open Set Wiener Wiener.Capacity Wiener.Comparison Wiener.LocalEnergy.Degenerate
open scoped Topology ENNReal

/-- The removal estimates telescope over the intermediate finite maxima. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.restoration_pinned_finite_telescope {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (a b R t₁ t₂ : ℝ) (ha : 0 < a) (_hR : 0 < R)
      (_hbt : b < t₁) (_htt : t₁ ≤ t₂) (_ht0 : t₂ < 0)
      (I : Finset ℕ) (s : ℕ → ℝ)
      (f : PParabolic.Space n × ℝ → ℝ) (θ : ℕ → PParabolic.Space n × ℝ → ℝ)
      (_hfc : Continuous f) (_hfcompact : HasCompactSupport f)
      (_hfb : ∀ z, 0 ≤ f z ∧ f z ≤ a)
      (_hfs : tsupport f ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂)
      (hθcompact : ∀ j ∈ I, HasCompactSupport (θ j))
      (_hθ : ∀ j ∈ I, Continuous (θ j) ∧
        (∀ z, 0 ≤ θ j z ∧ θ j z ≤ a) ∧
        tsupport (θ j) ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ ∧
        0 < s j ∧ ∀ z ∈ tsupport (θ j), z.2 < -s j)
      (V U : PParabolic.Space n × ℝ → ℝ) (_hV0 : V (0,0) = 0),
    let g : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI θ else 0
    (∀ T : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b (max T t₂ + 1) + 3
      ∀ z, z.2 ≤ T → V z = if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
        (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) f (x,z.2)).toReal) z.1) →
    (∀ T : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b (max T t₂ + 1) + 3
      ∀ z, z.2 ≤ T → U z = if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
        (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) (max f g) (x,z.2)).toReal) z.1) →
    U (0,0) ≤ C * ∑ j ∈ I,
      if hj : j ∈ I then
        (PParabolic.wholeSpaceCapacity hn p (tsupport (θ j)) a (hθcompact j hj) ha).toReal^
          (p.val.val/((n:ℝ)*(p.val.val-2)+p.val.val)) *
        (s j)^(-(n:ℝ)/((n:ℝ)*(p.val.val-2)+p.val.val)) else 0 := by
  classical
  obtain ⟨C,hC,hremove⟩ := Wiener.Necessity.restoration_pinned_removal_at_origin hn p
  refine ⟨C,hC,?_⟩
  intro a b R t₁ t₂ ha hR hbt htt ht0 I s f θ hfc hfcompact hfb hfs hθcompact hθ V U hV0
  dsimp only
  intro hV hU
  let g : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI θ else 0
  let ξ : {J : Finset ℕ // J ⊆ I} → PParabolic.Space n × ℝ → ℝ := fun J =>
    if hJ : J.val.Nonempty then max f (J.val.sup' hJ θ) else f
  let K : Set (PParabolic.Space n × ℝ) := tsupport f ∪ ⋃ j ∈ I, tsupport (θ j)
  have hK : IsCompact K := hfcompact.union (I.isCompact_biUnion (fun j hj => hθcompact j hj))
  have hKsub : K ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ := by
    apply union_subset hfs
    intro z hz
    rcases mem_iUnion.mp hz with ⟨j,hj⟩
    rcases mem_iUnion.mp hj with ⟨hj,hz⟩
    exact (hθ j hj).2.2.1 hz
  have hξdata (J : {J : Finset ℕ // J ⊆ I}) :
      Continuous (ξ J) ∧ HasCompactSupport (ξ J) ∧
      (∀ z, 0 ≤ ξ J z ∧ ξ J z ≤ a) ∧
      tsupport (ξ J) ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ := by
    by_cases hJ : J.val.Nonempty
    · have hcont : Continuous (J.val.sup' hJ θ) := by
        apply Finset.sup'_induction hJ θ (p := fun v : PParabolic.Space n × ℝ → ℝ => Continuous v)
        · intro u hu v hv
          exact hu.max hv
        · intro j hj
          exact (hθ j (J.property hj)).1
      have hsupSupport : Function.support (J.val.sup' hJ θ) ⊆ K := by
        apply Finset.sup'_induction hJ θ (p := fun v : PParabolic.Space n × ℝ → ℝ => Function.support v ⊆ K)
        · intro u hu v hv
          exact (Function.support_sup u v).trans (union_subset hu hv)
        · intro j hj z hz
          exact Or.inr (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨J.property hj,subset_closure hz⟩⟩)
      have hs : tsupport (ξ J) ⊆ K := by
        apply closure_minimal
        · simp only [ξ,dif_pos hJ]
          exact (Function.support_sup f (J.val.sup' hJ θ)).trans
            (union_subset (fun z hz => Or.inl (subset_closure hz)) hsupSupport)
        · exact hK.isClosed
      have hcontξ : Continuous (ξ J) := by
        have heq : ξ J = (fun z => max (f z) ((J.val.sup' hJ θ) z)) := by
          funext z
          simp only [ξ,dif_pos hJ,Pi.sup_apply]
        rw [heq]
        exact hfc.max hcont
      refine ⟨hcontξ,hK.of_isClosed_subset isClosed_closure hs,?_,hs.trans hKsub⟩
      intro z
      simp only [ξ,dif_pos hJ,Pi.sup_apply,Finset.sup'_apply]
      refine ⟨le_max_of_le_left (hfb z).1,max_le (hfb z).2 ?_⟩
      exact (Finset.sup'_le_iff hJ _).2 (fun j hj => ((hθ j (J.property hj)).2.1 z).2)
    · simpa only [ξ,dif_neg hJ] using And.intro hfc (And.intro hfcompact (And.intro hfb hfs))
  have hex (J : {J : Finset ℕ // J ⊆ I}) :=
    PParabolic.Boundary.Internal.Necessity.continuous_obstacle_global_gluing hn p R a b t₁ t₂ hR hbt htt (ξ J)
      (hξdata J).1 (hξdata J).2.2.1 (hξdata J).2.2.2
  choose P hPzero hPpin using hex
  let cost : ℕ → ℝ := fun j => if hj : j ∈ I then
    (PParabolic.wholeSpaceCapacity hn p (tsupport (θ j)) a (hθcompact j hj) ha).toReal^
      (p.val.val/((n:ℝ)*(p.val.val-2)+p.val.val)) *
      (s j)^(-(n:ℝ)/((n:ℝ)*(p.val.val-2)+p.val.val)) else 0
  have hind : ∀ (J : Finset ℕ) (hJ : J ⊆ I),
      P ⟨J,hJ⟩ (0,0) ≤ C * ∑ j ∈ J, cost j := by
    intro J
    induction J using Finset.induction_on with
    | empty =>
      intro hJ
      have heq : P ⟨∅,hJ⟩ = V := by
        funext z
        have hp := (hPpin ⟨∅,hJ⟩ z.2).2 z le_rfl
        simp only [ξ,Finset.not_nonempty_empty] at hp
        exact hp.trans (hV z.2 z le_rfl).symm
      rw [heq,hV0,Finset.sum_empty,mul_zero]
    | @insert j J hjnot ih =>
      intro hJI
      have hjI : j ∈ I := hJI (Finset.mem_insert_self ..)
      have hJI' : J ⊆ I := fun k hk => hJI (Finset.mem_insert_of_mem hk)
      have hξinsert : ξ ⟨insert j J,hJI⟩ = max (ξ ⟨J,hJI'⟩) (θ j) := by
        by_cases hJ : J.Nonempty
        · have hne : (insert j J).Nonempty := Finset.insert_nonempty ..
          simp only [ξ,dif_pos hne,dif_pos hJ,Finset.sup'_insert hJ]
          funext z
          change max (f z) (max (θ j z) ((J.sup' hJ θ) z)) = max (max (f z) ((J.sup' hJ θ) z)) (θ j z)
          ac_rfl
        · have he : J = ∅ := Finset.not_nonempty_iff_eq_empty.mp hJ
          subst J
          simp [ξ]
      have hpinQ : ∀ T : ℝ,
          let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b (max T t₂ + 1) + 3
          ∀ z, z.2 ≤ T → P ⟨insert j J,hJI⟩ z = if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) (max (ξ ⟨J,hJI'⟩) (θ j)) (x,z.2)).toReal) z.1 := by
        intro T
        dsimp only
        intro z hz
        have hp := (hPpin ⟨insert j J,hJI⟩ T).2 z hz
        rw [hξinsert] at hp
        exact hp
      have hend : ∀ z, -s j < z.2 → θ j z = 0 := by
        intro z hz
        apply image_eq_zero_of_notMem_tsupport
        intro hs
        have htime := (hθ j hjI).2.2.2.2 z hs
        linarith
      have hrem := hremove a b R t₁ t₂ (-s j) ha hR hbt htt ht0
        (neg_neg_of_pos (hθ j hjI).2.2.2.1) (ξ ⟨J,hJI'⟩) (θ j) (P ⟨J,hJI'⟩) (P ⟨insert j J,hJI⟩)
        (hξdata ⟨J,hJI'⟩).1 (hθ j hjI).1 (hξdata ⟨J,hJI'⟩).2.1 (hθcompact j hjI)
        (hξdata ⟨J,hJI'⟩).2.2.1 (hθ j hjI).2.1 (hξdata ⟨J,hJI'⟩).2.2.2 (hθ j hjI).2.2.1
        hend (fun T z hz => (hPpin ⟨J,hJI'⟩ T).2 z hz) hpinQ
      have hstep : P ⟨insert j J,hJI⟩ (0,0) - P ⟨J,hJI'⟩ (0,0) ≤ C * cost j := by
        simpa only [cost,dif_pos hjI,neg_neg,mul_assoc] using hrem.2
      rw [Finset.sum_insert hjnot,mul_add]
      have hprev := ih hJI'
      linarith only [hstep,hprev]
  have hξI : ξ ⟨I,Subset.rfl⟩ = max f g := by
    by_cases hi : I.Nonempty
    · simp only [ξ,g,dif_pos hi]
    · simp only [ξ,g,dif_neg hi]
      funext z
      exact (max_eq_left (hfb z).1).symm
  have heU : P ⟨I,Subset.rfl⟩ = U := by
    funext z
    have hp := (hPpin ⟨I,Subset.rfl⟩ z.2).2 z le_rfl
    rw [hξI] at hp
    exact hp.trans (hU z.2 z le_rfl).symm
  have hbound := hind I Subset.rfl
  rw [heU] at hbound
  simpa only [cost] using hbound
end Wiener.Necessity
end

public section
noncomputable section
namespace Wiener.Necessity
open Set Wiener Wiener.Capacity
open scoped ENNReal Topology

private theorem upperMainSourceGrowthThreshold_pos {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (hW : PParabolic.Boundary.Internal.Necessity.RemainderWaitingStatement hn p) : 0 < PParabolic.Boundary.Necessity.upperMainGrowthThreshold hn p hW := by
  let h₁ := hW
  let h₂ := Classical.choose_spec h₁
  let h₃ := Classical.choose_spec h₂
  let h₄ := Classical.choose_spec h₃
  let h₅ := Classical.choose_spec h₄
  let h₆ := Classical.choose_spec h₅
  exact h₆.1.1

/-- The support of the actual core cutoff has capacity at most that of its
source compact neighborhood. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.restoration_core_cutoff_support_capacity {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (h s : ℝ) (hh : 0 < h) (hs : 0 < s)
    (O : Set (PParabolic.Space n × ℝ)) (hO : IsCompact O)
    (θ : PParabolic.Space n × ℝ → ℝ) (hcθ : HasCompactSupport θ) (hθO : tsupport θ ⊆ O)
    (hband : O ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Icc (-9*s/2) (-3*s/2)) :
    (PParabolic.wholeSpaceCapacity hn p (tsupport θ) h hcθ hh).toReal ≤
      (PParabolic.wholeSpaceCapacity hn p O h hO hh).toReal := by
  have htime : O ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioo (-5*s) (-s) := by
    intro z hz
    have ht := (hband hz).2
    exact ⟨mem_univ _,by linarith [ht.1],by linarith [ht.2]⟩
  have hcap := PParabolic.Capacity.Internal.Necessity.wholeSpaceCompactCapacity_subset_from_outer hn p h hh (-5*s) (-s)
    (tsupport θ) O hcθ hO htime hθO
  have hfin : PParabolic.wholeSpaceCapacity hn p O h hO hh < ⊤ :=
    (PParabolic.Capacity.Internal.Necessity.wholeSpaceCompactCapacity_source hn p O h hO hh).2.2
  exact ENNReal.toReal_mono (ne_of_lt hfin) hcap
end Wiener.Necessity
end

public section
noncomputable section
namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Capacity Wiener.Sufficiency Wiener.Comparison Wiener.LocalEnergy.Degenerate
open scoped ENNReal Topology

end Wiener.Necessity
end

public section
noncomputable section
namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Capacity Wiener.Sufficiency Wiener.Comparison Wiener.LocalEnergy.Degenerate
open scoped ENNReal Topology

end Wiener.Necessity
end

public section
noncomputable section
namespace Wiener.Necessity
open Set Wiener Wiener.Capacity Wiener.Comparison Wiener.LocalEnergy.Weak Wiener.LocalEnergy.Degenerate
open scoped Topology ENNReal

/-- Assuming `U` agrees with the finite-cylinder reductions (`hpin`), its value
at zero is the pointwise reduction in every sufficiently large ball. -/
private theorem restoration_pinned_origin_finite_reduction {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (a b R t₁ t₂ : ℝ)
    (ha : 0 ≤ a) (hR : 0 < R) (hbt : b < t₁) (htt : t₁ ≤ t₂) (ht0 : t₂ < 0)
    (ψ U : PParabolic.Space n × ℝ → ℝ) (hc : Continuous ψ) (_hcompact : HasCompactSupport ψ)
    (hb : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (hs : tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂)
    (hpin : ∀ T : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b (max T t₂ + 1) + 3
      ∀ z, z.2 ≤ T → U z = if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
        (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,z.2)).toReal) z.1) :
    ∃ L₀ : ℝ, R < L₀ ∧ 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
      U (0,0) = (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b 2) ψ (0,0)).toReal := by
  have hb0 : b < 0 := (hbt.trans_le htt).trans ht0
  have hmax : max (1:ℝ) t₂ = 1 := max_eq_left (by linarith)
  have hH : max (1:ℝ) t₂ + 1 = 2 := by rw [hmax]; norm_num
  let L₀ := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b 2 + 3
  have hRlower := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_lower p.val p.property R a b 2 ha (by linarith : b ≤ 2)
  have hRL : R < L₀ := by dsimp [L₀]; linarith
  have hLpos : 0 < L₀ := hR.trans hRL
  obtain ⟨W,_hzero,hWpin,hlocal,_⟩ :=
    PParabolic.Boundary.Internal.Necessity.continuous_obstacle_whole_space_potential_complete_source hn p R a b t₁ t₂ hR hbt htt ψ hc hb hs
  have hUW : U = W := by
    funext z
    exact (hpin z.2 z le_rfl).trans ((hWpin z.2).2 z le_rfl).symm
  obtain ⟨V,hWV,_hVc,_hweak,_hVbounds,_hbot,_hside,_htrace,_hsol,_hoff,_hmin,_hsp,_hpointmin,_hfinite,_hcont,hext⟩ := hlocal 1
  refine ⟨L₀,hRL,hLpos,?_⟩
  intro L hLL
  have hLpos' : 0 < L := hLpos.trans_le hLL
  have hLL' : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b (max (1:ℝ) t₂ + 1) + 3 ≤ L := by
    rw [hH]
    exact hLL
  obtain ⟨Z,_hZc,hZfin,_hZcont,hZeq⟩ := hext L hLL'
  have hzL₀ : (0 : PParabolic.Space n) ∈ PParabolic.euclideanBall L₀ := by
    simpa [PParabolic.euclideanBall,PParabolic.spatialLength] using hLpos
  have hzL : (0 : PParabolic.Space n) ∈ PParabolic.euclideanBall L := by
    simpa [PParabolic.euclideanBall,PParabolic.spatialLength] using hLpos'
  have hUV := hWV (0,0) ⟨by simpa only [hH] using hzL₀,hb0,by norm_num⟩
  have hind := congrFun (hZeq 0 ⟨hb0.le,by simp only [hmax]; norm_num⟩) (0 : PParabolic.Space n)
  rw [hH] at hind
  have hVZ : V (0,0) = Z (0,0) := by
    change (PParabolic.euclideanBall L₀).indicator (fun x => V (x,0)) 0 =
      (PParabolic.euclideanBall L).indicator (fun x => Z (x,0)) 0 at hind
    rw [indicator_of_mem hzL₀,indicator_of_mem hzL] at hind
    exact hind
  have hfin := (hZfin (0,0) ⟨hzL,hb0,by simp only [hmax]; norm_num⟩).1
  rw [hH] at hfin
  rw [hUW,hUV,hVZ,hfin,EReal.toReal_coe]
end Wiener.Necessity
end

public section
noncomputable section
namespace Wiener.Necessity
open Set Wiener Wiener.Capacity Wiener.Comparison Wiener.LocalEnergy.Weak Wiener.LocalEnergy.Degenerate
open scoped Topology ENNReal

/-- Assuming `U` and `V` agree with their finite-cylinder reductions (`hU` and
`hV`), starting before the same compact obstacle does not change the potential
at the observation point. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.restoration_pinned_origin_cross_start {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (a a' : ℝ) (ha : 0 ≤ a) (ha' : 0 ≤ a')
    (ψ U V : PParabolic.Space n × ℝ → ℝ) (hc : Continuous ψ) (hcompact : HasCompactSupport ψ)
    (hb : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a) (hb' : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a')
    (b₁ R₁ t₁ t₂ b₂ R₂ s₁ s₂ : ℝ)
    (hR₁ : 0 < R₁) (hb₁ : b₁ < t₁) (ht₁₂ : t₁ ≤ t₂) (ht0 : t₂ < 0)
    (hR₂ : 0 < R₂) (hb₂ : b₂ < s₁) (hs₁₂ : s₁ ≤ s₂) (hs0 : s₂ < 0)
    (hs₁ : tsupport ψ ⊆ PParabolic.euclideanBall R₁ ×ˢ Icc t₁ t₂)
    (hs₂ : tsupport ψ ⊆ PParabolic.euclideanBall R₂ ×ˢ Icc s₁ s₂)
    (hU : ∀ T : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R₁ a b₁ (max T t₂ + 1) + 3
      ∀ z, z.2 ≤ T → U z = if z.2 ≤ b₁ then 0 else (PParabolic.euclideanBall L).indicator
        (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b₁) ψ (x,z.2)).toReal) z.1)
    (hV : ∀ T : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R₂ a' b₂ (max T s₂ + 1) + 3
      ∀ z, z.2 ≤ T → V z = if z.2 ≤ b₂ then 0 else (PParabolic.euclideanBall L).indicator
        (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b₂) ψ (x,z.2)).toReal) z.1) :
    U (0,0) = V (0,0) := by
  have hb10 : b₁ < 0 := (hb₁.trans_le ht₁₂).trans ht0
  have hb20 : b₂ < 0 := (hb₂.trans_le hs₁₂).trans hs0
  obtain ⟨L₁,hRL₁,hL₁,hfin₁⟩ := Wiener.Necessity.restoration_pinned_origin_finite_reduction hn p a b₁ R₁ t₁ t₂ ha hR₁ hb₁ ht₁₂ ht0 ψ U hc hcompact hb hs₁ hU
  obtain ⟨L₂,hRL₂,hL₂,hfin₂⟩ := Wiener.Necessity.restoration_pinned_origin_finite_reduction hn p a' b₂ R₂ s₁ s₂ ha' hR₂ hb₂ hs₁₂ hs0 ψ V hc hcompact hb' hs₂ hV
  let L := max L₁ L₂
  have hL : 0 < L := hL₁.trans_le (le_max_left _ _)
  have hR₁L : R₁ < L := hRL₁.trans_le (le_max_left _ _)
  have hfinite₁ := hfin₁ L (le_max_left _ _)
  have hfinite₂ := hfin₂ L (le_max_right _ _)
  have hz : ((0 : PParabolic.Space n), (0 : ℝ)) ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) (max b₁ b₂) 2 := by
    refine ⟨?_,max_lt hb10 hb20,by norm_num⟩
    simpa [PParabolic.euclideanBall,PParabolic.spatialLength] using hL
  have hsupport : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) (max b₁ b₂) 1 := by
    intro z hzψ
    have h₁ := hs₁ hzψ
    have h₂ := hs₂ hzψ
    refine ⟨lt_trans h₁.1 hR₁L,max_lt (hb₁.trans_le h₁.2.1) (hb₂.trans_le h₂.2.1),?_⟩
    linarith [h₁.2.2]
  have hred : PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b₁ 2) ψ (0,0) =
      PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b₂ 2) ψ (0,0) := by
    rcases lt_trichotomy b₁ b₂ with hlt | heq | hgt
    · have hs' : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b₂ 1 := by
        simpa only [max_eq_right hlt.le] using hsupport
      exact PParabolic.Capacity.Internal.Capacity.continuous_obstacle_finite_cross_start hn p.val (Or.inr p.property) L b₁ b₂ 1 2 a
        hL hlt (by linarith) (by norm_num) ha ψ hc hcompact hs' hb (0,0)
        (by simpa only [max_eq_right hlt.le] using hz)
    · rw [heq]
    · have hs' : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b₁ 1 := by
        simpa only [max_eq_left hgt.le] using hsupport
      exact (PParabolic.Capacity.Internal.Capacity.continuous_obstacle_finite_cross_start hn p.val (Or.inr p.property) L b₂ b₁ 1 2 a
        hL hgt (by linarith) (by norm_num) ha ψ hc hcompact hs' hb (0,0)
        (by simpa only [max_eq_left hgt.le] using hz)).symm
  exact hfinite₁.trans ((congrArg EReal.toReal hred).trans hfinite₂.symm)
end Wiener.Necessity
end

public section
noncomputable section
namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Capacity Wiener.Sufficiency
open Wiener.Comparison Wiener.LocalEnergy.Degenerate
open scoped ENNReal Topology
/-- Assuming the waiting-time statement `hW`, its growth data give a factor
`A` and the stated estimates for finite source families. -/
private theorem upper_main_joint_waiting_projection {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (hW : PParabolic.Boundary.Internal.Necessity.RemainderWaitingStatement hn p) :
    let L := PParabolic.Boundary.Necessity.upperMainGrowthScale hn p hW
    let Cstar := PParabolic.Boundary.Necessity.upperMainGrowthThreshold hn p hW
    let B := PParabolic.Boundary.Internal.Necessity.upperMainSourceGrowthCoefficient hn p hW
    ∃ A : ℝ, 1 < A ∧ ∀ T : PParabolic.IntrinsicData n p.val,
      T.scale = L → T.threshold = Cstar →
    ∀ (a R₀ : ℝ) (ha : 0 < a), 0 < R₀ →
      ∀ (I : Finset ℕ), (∀ j ∈ I, 1 ≤ j) →
      ∀ (q : ℕ → ℝ) (hq : ∀ j, 0 < q j),
      (∀ j ∈ I, q j < a ∧ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < q j) →
      let F : ℕ → Set (PParabolic.Space n × ℝ) := fun j =>
        PParabolic.Capacity.Internal.Necessity.outerRemainder (T.thetaᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ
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
          ENNReal.ofReal (B * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) *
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
            ∀ j ∈ I, ∃ O, IsOpen O ∧ F j ⊆ O ∧ EqOn U (fun _ => h) O
 := by
  classical
  intro L Cstar B
  let h₁ := hW
  let h₂ := Classical.choose_spec h₁
  let h₃ := Classical.choose_spec h₂
  let h₄ := Classical.choose_spec h₃
  let h₅ := Classical.choose_spec h₄
  let h₆ := Classical.choose_spec h₅
  let h₇ := h₆.2
  let h₈ := (Classical.choose_spec h₇).2
  obtain ⟨A,hA,hwait⟩ := (Classical.choose_spec h₈).2.2.2
  refine ⟨A,hA,?_⟩
  intro T hTL hTC
  have hCstar : 0 < Cstar := by rw [← hTC]; exact T.threshold_pos
  have hLs : p.val.val < 2 → L = 8 := by
    intro hp; rw [← hTL]; exact T.singular_scale hp
  have hTeq : (⟨T.theta,Classical.choose h₁,Classical.choose h₂,T.isOpen,T.isBounded,T.zero_mem_frontier,
      Classical.choose h₅,hCstar,hLs⟩ : PParabolic.IntrinsicData n p.val) = T := by
    rcases T with ⟨Θ,scale,threshold,hΘ,hbΘ,hzero,hscale,hthreshold,hsingular⟩
    dsimp only at hTL hTC ⊢
    subst scale
    subst threshold
    rfl
  have hwaitT := hwait T.theta T.isOpen T.isBounded T.zero_mem_frontier hCstar hLs
  rw [hTeq] at hwaitT
  exact hwaitT

/-- Assuming the waiting-time statement `hW : RemainderWaitingStatement hn p`,
there are finite source families, two whole-space potentials, and the
waiting-zero conclusion for the corresponding remainders. -/
private theorem upper_main_source_finite_obstacles_waiting {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (hW : PParabolic.Boundary.Internal.Necessity.RemainderWaitingStatement hn p) :
    let L := PParabolic.Boundary.Necessity.upperMainGrowthScale hn p hW
    let Cstar := PParabolic.Boundary.Necessity.upperMainGrowthThreshold hn p hW
    let B := PParabolic.Boundary.Internal.Necessity.upperMainSourceGrowthCoefficient hn p hW
    ∃ (A : ℝ) (hA : 1 < A),
    ∀ (T : PParabolic.IntrinsicData n p.val), T.scale = L →
      T.threshold = Cstar →
    ∀ (a R₀ : ℝ) (ha : 0 < a), 0 < R₀ →
    ∀ I : Finset ℕ, (∀ j ∈ I, 1 ≤ j) →
    ∀ (q : ℕ → ℝ) (hq : ∀ j, 0 < q j),
      (∀ j ∈ I, q j < a) →
      (∀ j ∈ I, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < q j) →
    let h := a/A
    let r : ℕ → ℝ := fun j => PParabolic.intrinsicRadius p.val j (q j) (hq j)
    let E : ℕ → Set (PParabolic.Space n × ℝ) := fun j => T.thetaᶜ ∩
      (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j))
    let F := fun j => PParabolic.Capacity.Internal.Necessity.outerRemainder (E j) (r j)
    let K := fun j => PParabolic.Capacity.Internal.Necessity.innerCore (E j) (r j)
    let d := fun j => PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j (q j) (hq j)
    ∃ (G O : ℕ → Set (PParabolic.Space n × ℝ)) (ψ θ : ℕ → PParabolic.Space n × ℝ → ℝ)
      (hG : ∀ j, IsCompact (G j)) (hO : ∀ j, IsCompact (O j)),
    (∀ j ∈ I,
      (F j ⊆ interior (G j) ∧ K j ⊆ interior (O j) ∧
       G j ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-9*PParabolic.intrinsicTime j/2) (-3*PParabolic.intrinsicTime j/2) ∧
       O j ⊆ PParabolic.euclideanBall (2*r j) ×ˢ Icc (-9*PParabolic.intrinsicTime j/2) (-3*PParabolic.intrinsicTime j/2) ∧
       ∃ e : ℝ, 0 < e ∧ ∀ z ∈ G j, e ≤ PParabolic.spatialLength z.1) ∧
      (ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ HasCompactSupport (ψ j) ∧ tsupport (ψ j) ⊆ G j ∧
       (∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ h) ∧
       ∃ V, IsOpen V ∧ F j ⊆ V ∧ EqOn (ψ j) (fun _ => h) V) ∧
      (ContDiff ℝ (⊤ : ℕ∞) (θ j) ∧ HasCompactSupport (θ j) ∧ tsupport (θ j) ⊆ O j ∧
       (∀ z, 0 ≤ θ j z ∧ θ j z ≤ h) ∧
       (∃ V, IsOpen V ∧ K j ⊆ V ∧ EqOn (θ j) (fun _ => h) V) ∧
       ∀ z ∈ tsupport (θ j), z.2 < -PParabolic.intrinsicTime j) ∧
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
          2*Cstar * q j * (r j)^n) ∧
    let f : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψ else 0
    let g : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI θ else 0
    ∃ R b t₁ t₂ : ℝ, R₀ < R ∧ b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < 0 ∧
      tsupport f ⊆ PParabolic.euclideanBall (3*R) ×ˢ Icc t₁ t₂ ∧
      tsupport g ⊆ PParabolic.euclideanBall (3*R) ×ˢ Icc t₁ t₂ ∧
    ∃ V U : PParabolic.Space n × ℝ → ℝ,
      V (0,0) = 0 ∧
      (∀ z, z.2 ≤ b → V z = 0 ∧ U z = 0) ∧
      ∀ H : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R) h b (max H t₂ + 1) + 3
        ∀ z, z.2 ≤ H →
          V z = (if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) f (x,z.2)).toReal) z.1) ∧
          U z = (if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) (max f g) (x,z.2)).toReal) z.1) := by
  classical
  intro L Cstar B
  obtain ⟨A,hA,hwait⟩ := upper_main_joint_waiting_projection hn p hW
  refine ⟨A,hA,?_⟩
  intro T hTL hTC a R₀ ha hR₀ I hj q hq hqa hω
  dsimp only
  let h : ℝ := a/A
  have hh : 0 < h := div_pos ha (by linarith)
  have hha : h ≤ a := (div_le_self ha.le (by linarith))
  let r := fun j => PParabolic.intrinsicRadius p.val j (q j) (hq j)
  let E := fun j => T.thetaᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ
    Icc (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j))
  let F := fun j => PParabolic.Capacity.Internal.Necessity.outerRemainder (E j) (r j)
  let K := fun j => PParabolic.Capacity.Internal.Necessity.innerCore (E j) (r j)
  let d := fun j => PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j (q j) (hq j)
  have hex (i : {j // j ∈ I}) := PParabolic.Boundary.Internal.Necessity.upper_main_source_cutoff_pair hn p hW T hTL hTC a h R₀ ha hh hha hR₀
    i.val (hj i.val i.property) (q i.val) (hq i.val) (hqa i.val i.property) (hω i.val i.property)
  choose G₀ O₀ ψ₀ θ₀ hG₀ hO₀ hOQ₀ hsite₀ using hex
  let G : ℕ → Set (PParabolic.Space n × ℝ) := fun j => if hj : j ∈ I then G₀ ⟨j,hj⟩ else ∅
  let O : ℕ → Set (PParabolic.Space n × ℝ) := fun j => if hj : j ∈ I then O₀ ⟨j,hj⟩ else ∅
  let ψ : ℕ → PParabolic.Space n × ℝ → ℝ := fun j => if hj : j ∈ I then ψ₀ ⟨j,hj⟩ else 0
  let θ : ℕ → PParabolic.Space n × ℝ → ℝ := fun j => if hj : j ∈ I then θ₀ ⟨j,hj⟩ else 0
  have hG : ∀ j, IsCompact (G j) := by
    intro j
    by_cases hi : j ∈ I
    · simpa only [G,dif_pos hi] using hG₀ ⟨j,hi⟩
    · simp only [G,dif_neg hi,isCompact_empty]
  have hO : ∀ j, IsCompact (O j) := by
    intro j
    by_cases hi : j ∈ I
    · simpa only [O,dif_pos hi] using hO₀ ⟨j,hi⟩
    · simp only [O,dif_neg hi,isCompact_empty]
  have hsites (j : ℕ) (hi : j ∈ I) := hsite₀ ⟨j,hi⟩
  have hgeom (j : ℕ) (hi : j ∈ I) :
      F j ⊆ interior (G j) ∧ K j ⊆ interior (O j) ∧
      G j ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-9*PParabolic.intrinsicTime j/2) (-3*PParabolic.intrinsicTime j/2) ∧
      O j ⊆ PParabolic.euclideanBall (2*r j) ×ˢ Icc (-9*PParabolic.intrinsicTime j/2) (-3*PParabolic.intrinsicTime j/2) ∧
      ∃ e : ℝ, 0 < e ∧ ∀ z ∈ G j, e ≤ PParabolic.spatialLength z.1 := by
    rcases hsite₀ ⟨j,hi⟩ with ⟨hFG,hKO,hGB,hOB,hfar,_⟩
    simpa only [G,O,dif_pos hi,F,K,E,r] using And.intro hFG (And.intro hKO (And.intro hGB (And.intro hOB hfar)))
  have hψdata (j : ℕ) (hi : j ∈ I) :
      ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ HasCompactSupport (ψ j) ∧ tsupport (ψ j) ⊆ G j ∧
      (∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ h) ∧
      ∃ W, IsOpen W ∧ F j ⊆ W ∧ EqOn (ψ j) (fun _ => h) W := by
    rcases hsite₀ ⟨j,hi⟩ with ⟨_,_,_,_,_,hsm,_,hc,_,hs,_,hb,_,hn,_⟩
    simpa only [ψ,G,dif_pos hi,F,E,r] using And.intro hsm (And.intro hc (And.intro hs (And.intro hb hn)))
  have hθdata (j : ℕ) (hi : j ∈ I) :
      ContDiff ℝ (⊤ : ℕ∞) (θ j) ∧ HasCompactSupport (θ j) ∧ tsupport (θ j) ⊆ O j ∧
      (∀ z, 0 ≤ θ j z ∧ θ j z ≤ h) ∧
      (∃ W, IsOpen W ∧ K j ⊆ W ∧ EqOn (θ j) (fun _ => h) W) ∧
      ∀ z ∈ tsupport (θ j), z.2 < -PParabolic.intrinsicTime j := by
    rcases hsite₀ ⟨j,hi⟩ with ⟨_,_,_,_,_,_,hsm,_,hc,_,hs,_,hb,_,hn,ht,_⟩
    simpa only [θ,O,dif_pos hi,K,E,r] using And.intro hsm (And.intro hc (And.intro hs (And.intro hb (And.intro hn ht))))
  have hcapG (j : ℕ) (hi : j ∈ I) := (hsites j hi).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hψfinite : ∀ j ∈ I, 0 < PParabolic.intrinsicTime j ∧ IsCompact (G j) ∧
      G j ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-(9/2:ℝ)*PParabolic.intrinsicTime j) (-(3/2:ℝ)*PParabolic.intrinsicTime j) ∧
      ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ tsupport (ψ j) ⊆ G j ∧ ∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ h := by
    intro j hi
    refine ⟨(PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p.val j (q j) (hq j)).1,hG j,?_,(hψdata j hi).1,(hψdata j hi).2.2.1,(hψdata j hi).2.2.2.1⟩
    intro z hz
    have hz' := (hgeom j hi).2.2.1 hz
    exact ⟨hz'.1,by linarith [hz'.2.1],by linarith [hz'.2.2]⟩
  have hθfinite : ∀ j ∈ I, 0 < PParabolic.intrinsicTime j ∧ IsCompact (O j) ∧
      O j ⊆ PParabolic.euclideanBall (2*r j) ×ˢ Icc (-(9/2:ℝ)*PParabolic.intrinsicTime j) (-(3/2:ℝ)*PParabolic.intrinsicTime j) ∧
      ContDiff ℝ (⊤ : ℕ∞) (θ j) ∧ tsupport (θ j) ⊆ O j ∧ ∀ z, 0 ≤ θ j z ∧ θ j z ≤ h := by
    intro j hi
    refine ⟨(PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p.val j (q j) (hq j)).1,hO j,?_,(hθdata j hi).1,(hθdata j hi).2.2.1,(hθdata j hi).2.2.2.1⟩
    intro z hz
    have hz' := (hgeom j hi).2.2.2.1 hz
    exact ⟨hz'.1,by linarith [hz'.2.1],by linarith [hz'.2.2]⟩
  obtain ⟨R,hR,b,t₁,t₂,hbt,htt,ht0,hfs,hgs,V,U,hzero,hpin⟩ :=
    PParabolic.Boundary.Internal.Necessity.restoration_source_band_potentials_with_support hn p R₀ h hR₀ hh.le I r PParabolic.intrinsicTime ψ θ G O hψfinite hθfinite
  have hWG : ∀ j ∈ I, ∀ R, 0 < R →
      PParabolic.wholeSpaceCapacity hn p (G j ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
        ((hG j).inter_right (isClosed_closure.prod isClosed_univ)) ha ≤
      ENNReal.ofReal (PParabolic.Boundary.Internal.Necessity.upperMainSourceGrowthCoefficient hn p hW * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) *
        (PParabolic.intrinsicTime j)^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val)) := by
    intro j hi
    simpa only [G,dif_pos hi] using hcapG j hi
  have hWsite := hwait T hTL hTC a R₀ ha hR₀ I hj q hq (fun j hi => ⟨hqa j hi,hω j hi⟩) G hG
    (fun j hi => (hgeom j hi).1) (fun j hi => (hψfinite j hi).2.2.1)
    (fun j hi => (hgeom j hi).2.2.2.2) hWG ψ
    (fun j hi => (hψdata j hi).1) (fun j hi => (hψdata j hi).2.2.2.1)
    (fun j hi => (hψdata j hi).2.2.2.2) (fun j hi => (hψdata j hi).2.2.1)
  obtain ⟨bw,sw₁,sw₂,hbw,hsw,hsw0,hsfw,Vw,hVwpin,hVw0,_⟩ := hWsite
  obtain ⟨hfc,hcompactf,hfb,_⟩ := PParabolic.Boundary.Internal.Necessity.remainder_finite_obstacle_common_cylinder
    R₀ h hR₀ hh.le I PParabolic.intrinsicTime ψ G hψfinite
  let hw : ℝ := if I.Nonempty then h else 0
  have hhw : 0 ≤ hw := by dsimp [hw]; split <;> positivity
  have hfbw : ∀ z, 0 ≤ (if hi : I.Nonempty then I.sup' hi ψ else 0) z ∧
      (if hi : I.Nonempty then I.sup' hi ψ else 0) z ≤ hw := by
    intro z
    by_cases hi : I.Nonempty
    · simpa only [hw,if_pos hi] using hfb z
    · simp only [hw,if_neg hi,dif_neg hi,Pi.zero_apply,le_refl,and_self]
  have hVeq := PParabolic.Boundary.Internal.Necessity.restoration_pinned_origin_cross_start hn p h hw hh.le hhw
    _ V Vw hfc hcompactf hfb hfbw b (3*R) t₁ t₂ bw (3*R₀) sw₁ sw₂
    (by have := hR₀.trans hR; positivity) hbt htt ht0 (by positivity) hbw hsw hsw0
    hfs hsfw (fun H z hz => ((hpin H).2 z hz).1) hVwpin
  have hV0 : V (0,0) = 0 := hVeq.trans hVw0
  refine ⟨G,O,ψ,θ,hG,hO,?_,R,b,t₁,t₂,hR,hbt,htt,ht0,hfs,hgs,V,U,hV0,hzero,?_⟩
  · intro j hi
    refine ⟨hgeom j hi,hψdata j hi,hθdata j hi,hWG j hi,?_,?_⟩
    · simpa only [O,dif_pos hi,d] using hOQ₀ ⟨j,hi⟩
    · have hchain := (hsites j hi).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      simpa only [O,dif_pos hi,d,r] using hchain
  · intro H z hz
    exact (hpin H).2 z hz
end Wiener.Necessity
end

public section
noncomputable section
namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Capacity Wiener.Sufficiency
open Wiener.Comparison Wiener.LocalEnergy.Degenerate
open scoped ENNReal Topology
private theorem upper_main_restore_cores_positive_sequence {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (hW : PParabolic.Boundary.Internal.Necessity.RemainderWaitingStatement hn p) :
    let L := PParabolic.Boundary.Necessity.upperMainGrowthScale hn p hW
    let Cstar := PParabolic.Boundary.Necessity.upperMainGrowthThreshold hn p hW
    let B := PParabolic.Boundary.Internal.Necessity.upperMainSourceGrowthCoefficient hn p hW
    ∃ (A : ℝ) (hA : 1 < A) (C : ℝ) (_hC : 0 < C),
    ∀ (T : PParabolic.IntrinsicData n p.val), T.scale = L →
      T.threshold = Cstar →
    ∀ (a R₀ : ℝ) (ha : 0 < a), 0 < R₀ →
    ∀ I : Finset ℕ, (∀ j ∈ I, 1 ≤ j) →
    ∀ (q : ℕ → ℝ) (hq : ∀ j, 0 < q j),
      (∀ j ∈ I, q j < a) →
      (∀ j ∈ I, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < q j) →
    let h := a/A
    let r : ℕ → ℝ := fun j => PParabolic.intrinsicRadius p.val j (q j) (hq j)
    let E : ℕ → Set (PParabolic.Space n × ℝ) := fun j => T.thetaᶜ ∩
      (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j))
    let F := fun j => PParabolic.Capacity.Internal.Necessity.outerRemainder (E j) (r j)
    let K := fun j => PParabolic.Capacity.Internal.Necessity.innerCore (E j) (r j)
    let d := fun j => PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j (q j) (hq j)
    ∃ (G O : ℕ → Set (PParabolic.Space n × ℝ)) (ψ θ : ℕ → PParabolic.Space n × ℝ → ℝ)
      (hG : ∀ j, IsCompact (G j)) (hO : ∀ j, IsCompact (O j)),
    (∀ j ∈ I,
      (F j ⊆ interior (G j) ∧ K j ⊆ interior (O j) ∧
       G j ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-9*PParabolic.intrinsicTime j/2) (-3*PParabolic.intrinsicTime j/2) ∧
       O j ⊆ PParabolic.euclideanBall (2*r j) ×ˢ Icc (-9*PParabolic.intrinsicTime j/2) (-3*PParabolic.intrinsicTime j/2) ∧
       ∃ e : ℝ, 0 < e ∧ ∀ z ∈ G j, e ≤ PParabolic.spatialLength z.1) ∧
      (ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ HasCompactSupport (ψ j) ∧ tsupport (ψ j) ⊆ G j ∧
       (∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ h) ∧
       ∃ V, IsOpen V ∧ F j ⊆ V ∧ EqOn (ψ j) (fun _ => h) V) ∧
      (ContDiff ℝ (⊤ : ℕ∞) (θ j) ∧ HasCompactSupport (θ j) ∧ tsupport (θ j) ⊆ O j ∧
       (∀ z, 0 ≤ θ j z ∧ θ j z ≤ h) ∧
       (∃ V, IsOpen V ∧ K j ⊆ V ∧ EqOn (θ j) (fun _ => h) V) ∧
       ∀ z ∈ tsupport (θ j), z.2 < -PParabolic.intrinsicTime j) ∧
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
          2*Cstar * q j * (r j)^n) ∧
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
      ∀ j ∈ I, q j * (r j)^n =
        (q j)^(((n:ℝ)*(p.val.val-2)+p.val.val)/p.val.val) *
          (PParabolic.intrinsicTime j)^((n:ℝ)/p.val.val) := by
  classical
  intro L Cstar B
  obtain ⟨C₀,hC₀,htelescope⟩ := PParabolic.Boundary.Internal.Necessity.restoration_pinned_finite_telescope hn p
  obtain ⟨A,hA,hsource⟩ := upper_main_source_finite_obstacles_waiting hn p hW
  let ell : ℝ := (n:ℝ)*(p.val.val-2)+p.val.val
  have hp0 : 0 < p.val.val := by linarith [p.property]
  have hdiff : 0 < p.val.val-2 := sub_pos.mpr p.property
  have hell : 0 < ell := by dsimp [ell]; positivity
  let D : ℝ := (2*PParabolic.Boundary.Necessity.upperMainGrowthThreshold hn p hW)^(p.val.val/ell)
  have hD : 0 < D := Real.rpow_pos_of_pos (mul_pos (by norm_num) (upperMainSourceGrowthThreshold_pos hn p hW)) _
  let C : ℝ := C₀*D
  refine ⟨A,hA,C,mul_pos hC₀ hD,?_⟩
  intro T hTL hTC a R₀ ha hR₀ I hj q hq hqa hω
  dsimp only
  let h : ℝ := a/A
  have hh : 0 < h := div_pos ha (by linarith)
  let r := fun j => PParabolic.intrinsicRadius p.val j (q j) (hq j)
  obtain ⟨G,O,ψ,θ,hG,hO,hsite,R,b,t₁,t₂,hR,hbt,htt,ht0,hfs,hgs,V,U,hV0,hzero,hpin⟩ :=
    hsource T hTL hTC a R₀ ha hR₀ I hj q hq hqa hω
  let f : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψ else 0
  let g : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI θ else 0
  have hψfinite : ∀ j ∈ I, 0 < PParabolic.intrinsicTime j ∧ IsCompact (G j) ∧
      G j ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-(9/2:ℝ)*PParabolic.intrinsicTime j) (-(3/2:ℝ)*PParabolic.intrinsicTime j) ∧
      ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ tsupport (ψ j) ⊆ G j ∧ ∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ h := by
    intro j hi
    refine ⟨(PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p.val j (q j) (hq j)).1,hG j,?_,(hsite j hi).2.1.1,(hsite j hi).2.1.2.2.1,(hsite j hi).2.1.2.2.2.1⟩
    intro z hz
    have ht := (hsite j hi).1.2.2.1 hz
    exact ⟨ht.1,by linarith [ht.2.1],by linarith [ht.2.2]⟩
  obtain ⟨hfc,hfcompact,hfb,_hdom,_hempty,_b,_t₁,_t₂,_hb,_ht,_hend,_hs⟩ :=
    PParabolic.Boundary.Internal.Necessity.remainder_finite_obstacle_common_cylinder R₀ h hR₀ hh.le I PParabolic.intrinsicTime ψ G hψfinite
  have hθcompact : ∀ j ∈ I, HasCompactSupport (θ j) := fun j hi => (hsite j hi).2.2.1.2.1
  have hθsg (j : ℕ) (hi : j ∈ I) : tsupport (θ j) ⊆ tsupport g := by
    apply closure_mono
    intro z hz
    have hI : I.Nonempty := ⟨j,hi⟩
    have hjg : θ j z ≤ g z := by
      simp only [g,dif_pos hI,Finset.sup'_apply]
      exact Finset.le_sup' (fun j => θ j z) hi
    have hjpos : 0 < θ j z := lt_of_le_of_ne ((hsite j hi).2.2.1.2.2.2.1 z).1 (Ne.symm hz)
    exact ne_of_gt (hjpos.trans_le hjg)
  have hθdata : ∀ j ∈ I, Continuous (θ j) ∧
      (∀ z, 0 ≤ θ j z ∧ θ j z ≤ h) ∧
      tsupport (θ j) ⊆ PParabolic.euclideanBall (3*R) ×ˢ Icc t₁ t₂ ∧
      0 < PParabolic.intrinsicTime j ∧ ∀ z ∈ tsupport (θ j), z.2 < -PParabolic.intrinsicTime j := by
    intro j hi
    exact ⟨(hsite j hi).2.2.1.1.continuous,(hsite j hi).2.2.1.2.2.2.1,
      (hθsg j hi).trans hgs,(PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p.val j (q j) (hq j)).1,(hsite j hi).2.2.1.2.2.2.2.2⟩
  have htel := htelescope h b (3*R) t₁ t₂ hh (by have := hR₀.trans hR; positivity) hbt htt ht0
    I PParabolic.intrinsicTime f θ hfc hfcompact hfb hfs hθcompact hθdata V U hV0
    (fun H z hz => (hpin H z hz).1) (fun H z hz => (hpin H z hz).2)
  let cost : ℕ → ℝ := fun j => if hi : j ∈ I then
    (PParabolic.wholeSpaceCapacity hn p (tsupport (θ j)) h (hθcompact j hi) hh).toReal^(p.val.val/ell) *
      (PParabolic.intrinsicTime j)^(-(n:ℝ)/ell) else 0
  let sourceCost : ℕ → ℝ := fun j => (q j * (r j)^n)^(p.val.val/ell) *
    (PParabolic.intrinsicTime j)^(-(n:ℝ)/ell)
  have hcost (j : ℕ) (hi : j ∈ I) : cost j ≤ D * sourceCost j := by
    obtain ⟨hOQ,hmono,hfinite⟩ := (hsite j hi).2.2.2.2
    have hsupportCap := PParabolic.Boundary.Internal.Necessity.restoration_core_cutoff_support_capacity hn p h (PParabolic.intrinsicTime j) hh
      (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p.val j (q j) (hq j)).1 (O j) (hO j) (θ j) (hθcompact j hi)
      (hsite j hi).2.2.1.2.2.1
      (fun z hz => ⟨mem_univ _,((hsite j hi).1.2.2.2.1 hz).2⟩)
    have hcap : (PParabolic.wholeSpaceCapacity hn p (tsupport (θ j)) h (hθcompact j hi) hh).toReal ≤
        2*PParabolic.Boundary.Necessity.upperMainGrowthThreshold hn p hW * q j * (r j)^n := hsupportCap.trans (hmono.trans hfinite)
    have hpow := Real.rpow_le_rpow ENNReal.toReal_nonneg hcap (le_of_lt (div_pos hp0 hell))
    have hqmass : 0 ≤ q j * (r j)^n := by
      have hr : 0 < r j := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p.val j (q j) (hq j)).2.1
      exact mul_nonneg (hq j).le (pow_nonneg hr.le _)
    have heq : (2*PParabolic.Boundary.Necessity.upperMainGrowthThreshold hn p hW * q j * (r j)^n)^(p.val.val/ell) =
        D * (q j * (r j)^n)^(p.val.val/ell) := by
      rw [show 2*PParabolic.Boundary.Necessity.upperMainGrowthThreshold hn p hW * q j * (r j)^n =
        (2*PParabolic.Boundary.Necessity.upperMainGrowthThreshold hn p hW)*(q j*(r j)^n) by ring,
        Real.mul_rpow (by positivity [upperMainSourceGrowthThreshold_pos hn p hW]) hqmass]
    have hcost' := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (le_of_lt (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p.val j (q j) (hq j)).1) (-(n:ℝ)/ell))
    rw [heq] at hcost'
    simpa only [cost,dif_pos hi,sourceCost,mul_assoc] using hcost'
  have hsum : (∑ j ∈ I, cost j) ≤ D * ∑ j ∈ I, sourceCost j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hcost
  have hbound : U (0,0) ≤ C * ∑ j ∈ I, sourceCost j := by
    calc
      U (0,0) ≤ C₀ * ∑ j ∈ I, cost j := htel
      _ ≤ C₀ * (D * ∑ j ∈ I, sourceCost j) := mul_le_mul_of_nonneg_left hsum hC₀.le
      _ = C * ∑ j ∈ I, sourceCost j := by dsimp [C]; ring
  have hpower (j : ℕ) (_hi : j ∈ I) := PParabolic.Boundary.Internal.Necessity.restoration_source_radius_power_identities n j p.val p.property (q j) (hq j)
  have hsumEq : (∑ j ∈ I, sourceCost j) = ∑ j ∈ I, q j := by
    apply Finset.sum_congr rfl
    intro j hi
    exact (hpower j hi).2
  refine ⟨G,O,ψ,θ,hG,hO,hsite,R,b,t₁,t₂,hR,hbt,htt,ht0,hfs,hgs,V,U,hV0,hzero,hpin,hbound,?_,?_⟩
  · change C * (∑ j ∈ I, sourceCost j) = C * ∑ j ∈ I, q j
    rw [hsumEq]
  · intro j hi
    exact (hpower j hi).1
end Wiener.Necessity
end

public section
noncomputable section
namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Capacity Wiener.Sufficiency Wiener.Comparison Wiener.LocalEnergy.Degenerate
open scoped ENNReal Topology
theorem _root_.PParabolic.Boundary.Internal.Necessity.upper_main_restore_cores_source {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (hW : PParabolic.Boundary.Internal.Necessity.RemainderWaitingStatement hn p) :
    let L := PParabolic.Boundary.Necessity.upperMainGrowthScale hn p hW
    let Cstar := PParabolic.Boundary.Necessity.upperMainGrowthThreshold hn p hW
    let _B := PParabolic.Boundary.Internal.Necessity.upperMainSourceGrowthCoefficient hn p hW
    ∃ (A : ℝ) (hA : 1 < A) (C : ℝ) (_hC : 0 < C),
    ∀ (T : PParabolic.IntrinsicData n p.val), T.scale = L →
      T.threshold = Cstar →
    ∀ (a R₀ : ℝ) (ha : 0 < a), 0 < R₀ →
    ∀ I : Finset ℕ, (∀ j ∈ I, 1 ≤ j) →
    ∀ (q₀ : ℕ → ℝ) (hq₀ : ∀ j ∈ I, 0 < q₀ j),
      (∀ j ∈ I, q₀ j < a) →
      (∀ j ∈ I, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < q₀ j) →
    let q : ℕ → ℝ := fun j => if _hj : j ∈ I then q₀ j else 1
    let hq : ∀ j, 0 < q j := by
      intro j
      dsimp [q]
      split
      · next hj => exact hq₀ j hj
      · norm_num
    let h := a/A
    let r : ℕ → ℝ := fun j => PParabolic.intrinsicRadius p.val j (q j) (hq j)
    let E : ℕ → Set (PParabolic.Space n × ℝ) := fun j => T.thetaᶜ ∩
      (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j))
    let F := fun j => PParabolic.Capacity.Internal.Necessity.outerRemainder (E j) (r j)
    let K := fun j => PParabolic.Capacity.Internal.Necessity.innerCore (E j) (r j)
    let d := fun j => PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j (q j) (hq j)
    ∃ (G O : ℕ → Set (PParabolic.Space n × ℝ)) (ψ θ : ℕ → PParabolic.Space n × ℝ → ℝ)
      (hG : ∀ j, IsCompact (G j)) (hO : ∀ j, IsCompact (O j)),
    (∀ j ∈ I,
      (F j ⊆ interior (G j) ∧ K j ⊆ interior (O j) ∧
       G j ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-9*PParabolic.intrinsicTime j/2) (-3*PParabolic.intrinsicTime j/2) ∧
       O j ⊆ PParabolic.euclideanBall (2*r j) ×ˢ Icc (-9*PParabolic.intrinsicTime j/2) (-3*PParabolic.intrinsicTime j/2) ∧
       ∃ e : ℝ, 0 < e ∧ ∀ z ∈ G j, e ≤ PParabolic.spatialLength z.1) ∧
      (ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ HasCompactSupport (ψ j) ∧ tsupport (ψ j) ⊆ G j ∧
       (∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ h) ∧
       ∃ V, IsOpen V ∧ F j ⊆ V ∧ EqOn (ψ j) (fun _ => h) V) ∧
      (ContDiff ℝ (⊤ : ℕ∞) (θ j) ∧ HasCompactSupport (θ j) ∧ tsupport (θ j) ⊆ O j ∧
       (∀ z, 0 ≤ θ j z ∧ θ j z ≤ h) ∧
       (∃ V, IsOpen V ∧ K j ⊆ V ∧ EqOn (θ j) (fun _ => h) V) ∧
       ∀ z ∈ tsupport (θ j), z.2 < -PParabolic.intrinsicTime j) ∧
      (∀ R : ℝ, 0 < R →
        PParabolic.wholeSpaceCapacity hn p (G j ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
          ((hG j).inter_right (isClosed_closure.prod isClosed_univ)) ha ≤
          ENNReal.ofReal (PParabolic.Boundary.Internal.Necessity.upperMainSourceGrowthCoefficient hn p hW * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) *
            (PParabolic.intrinsicTime j)^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val))) ∧
      ∃ hOQ : O j ⊆ PParabolic.Capacity.cylinder (d j),
        let dO : PParabolic.CapacityDatum n := {d j with compactSet := O j, isCompact := hO j, subset := hOQ}
        (PParabolic.wholeSpaceCapacity hn p (O j) h (hO j) (div_pos ha (by linarith))).toReal ≤
          (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p.val (Or.inr p.property) dO).toReal ∧
        (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p.val (Or.inr p.property) dO).toReal ≤
          2*PParabolic.Boundary.Necessity.upperMainGrowthThreshold hn p hW * q j * (r j)^n) ∧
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
          (PParabolic.intrinsicTime j)^(-(n:ℝ)/((n:ℝ)*(p.val.val-2)+p.val.val))) = C * ∑ j ∈ I, q₀ j ∧
      (∀ j ∈ I, q j * (r j)^n =
        (q j)^(((n:ℝ)*(p.val.val-2)+p.val.val)/p.val.val) *
          (PParabolic.intrinsicTime j)^((n:ℝ)/p.val.val)) ∧
      max f g = (if hI : I.Nonempty then I.sup' hI (fun j => max (ψ j) (θ j)) else 0) := by
  classical
  intro L Cstar _B
  obtain ⟨A,hA,C,hC,hmain⟩ := Wiener.Necessity.upper_main_restore_cores_positive_sequence hn p hW
  refine ⟨A,hA,C,hC,?_⟩
  intro T hTL hTC a R₀ ha hR₀ I hj q₀ hq₀ hqa hω
  dsimp only
  let q : ℕ → ℝ := fun j => if _hj : j ∈ I then q₀ j else 1
  have hq : ∀ j, 0 < q j := by
    intro j
    dsimp [q]
    split
    · next hi => exact hq₀ j hi
    · norm_num
  have heq (j : ℕ) (hi : j ∈ I) : q j = q₀ j := by simp only [q,dif_pos hi]
  have hqa' : ∀ j ∈ I, q j < a := by intro j hi; rw [heq j hi]; exact hqa j hi
  have hω' : ∀ j ∈ I, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < q j := by
    intro j hi
    rw [heq j hi]
    exact hω j hi
  have hsum : (∑ j ∈ I, q j) = ∑ j ∈ I, q₀ j := Finset.sum_congr rfl heq
  have hresult := hmain T hTL hTC a R₀ ha hR₀ I hj q hq hqa' hω'
  simp only [hsum] at hresult
  obtain ⟨G,O,ψ,θ,hG,hO,hsite,R,b,t₁,t₂,hR,hbt,htt,ht0,hfs,hgs,V,U,hV0,hzero,hpin,hbound,hsumeq,hpower⟩ := hresult
  refine ⟨G,O,ψ,θ,hG,hO,hsite,R,b,t₁,t₂,hR,hbt,htt,ht0,hfs,hgs,V,U,hV0,hzero,hpin,hbound,hsumeq,hpower,?_⟩
  by_cases hI : I.Nonempty
  · simp only [dif_pos hI]
    exact PParabolic.Boundary.Internal.Necessity.restoration_paired_max_identity I hI ψ θ
  · simp only [dif_neg hI]
    funext z
    change max (0 : ℝ) 0 = 0
    exact max_self 0
end Wiener.Necessity
end

public section
noncomputable section
namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Capacity Wiener.Sufficiency Wiener.Comparison Wiener.LocalEnergy.Degenerate
open scoped ENNReal Topology
private theorem upper_main_fixed_finite_obstacles_waiting {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (hW : PParabolic.Boundary.Internal.Necessity.RemainderWaitingStatement hn p) :
    let L := PParabolic.Boundary.Necessity.upperMainGrowthScale hn p hW
    let Cstar := PParabolic.Boundary.Necessity.upperMainGrowthThreshold hn p hW
    let B := PParabolic.Boundary.Internal.Necessity.upperMainSourceGrowthCoefficient hn p hW
    ∃ (A : ℝ) (hA : 1 < A),
    ∀ (T : PParabolic.IntrinsicData n p.val), T.scale = L →
      T.threshold = Cstar →
    ∀ (a R₀ : ℝ) (ha : 0 < a), 0 < R₀ →
    ∀ I : Finset ℕ, (∀ j ∈ I, 1 ≤ j) →
    ∀ (q : ℕ → ℝ) (hq : ∀ j, 0 < q j),
      (∀ j ∈ I, q j < a) →
      (∀ j ∈ I, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < q j) →
    let h := a/A
    let r : ℕ → ℝ := fun j => PParabolic.intrinsicRadius p.val j (q j) (hq j)
    let E : ℕ → Set (PParabolic.Space n × ℝ) := fun j => T.thetaᶜ ∩
      (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j))
    let F := fun j => PParabolic.Capacity.Internal.Necessity.outerRemainder (E j) (r j)
    let K := fun j => PParabolic.Capacity.Internal.Necessity.innerCore (E j) (r j)
    let d := fun j => PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j (q j) (hq j)
    ∀ (G O : ℕ → Set (PParabolic.Space n × ℝ)) (ψ θ : ℕ → PParabolic.Space n × ℝ → ℝ)
      (hG : ∀ j, IsCompact (G j)) (hO : ∀ j, IsCompact (O j)),
    (∀ j ∈ I,
      (F j ⊆ interior (G j) ∧ K j ⊆ interior (O j) ∧
       G j ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-9*PParabolic.intrinsicTime j/2) (-3*PParabolic.intrinsicTime j/2) ∧
       O j ⊆ PParabolic.euclideanBall (2*r j) ×ˢ Icc (-9*PParabolic.intrinsicTime j/2) (-3*PParabolic.intrinsicTime j/2) ∧
       ∃ e : ℝ, 0 < e ∧ ∀ z ∈ G j, e ≤ PParabolic.spatialLength z.1) ∧
      (ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ HasCompactSupport (ψ j) ∧ tsupport (ψ j) ⊆ G j ∧
       (∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ h) ∧
       ∃ V, IsOpen V ∧ F j ⊆ V ∧ EqOn (ψ j) (fun _ => h) V) ∧
      (ContDiff ℝ (⊤ : ℕ∞) (θ j) ∧ HasCompactSupport (θ j) ∧ tsupport (θ j) ⊆ O j ∧
       (∀ z, 0 ≤ θ j z ∧ θ j z ≤ h) ∧
       (∃ V, IsOpen V ∧ K j ⊆ V ∧ EqOn (θ j) (fun _ => h) V) ∧
       ∀ z ∈ tsupport (θ j), z.2 < -PParabolic.intrinsicTime j) ∧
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
          2*Cstar * q j * (r j)^n) →
    let f : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψ else 0
    let g : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI θ else 0
    ∃ R b t₁ t₂ : ℝ, R₀ < R ∧ b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < 0 ∧
      tsupport f ⊆ PParabolic.euclideanBall (3*R) ×ˢ Icc t₁ t₂ ∧
      tsupport g ⊆ PParabolic.euclideanBall (3*R) ×ˢ Icc t₁ t₂ ∧
    ∃ V U : PParabolic.Space n × ℝ → ℝ,
      V (0,0) = 0 ∧
      (∀ z, z.2 ≤ b → V z = 0 ∧ U z = 0) ∧
      ∀ H : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R) h b (max H t₂ + 1) + 3
        ∀ z, z.2 ≤ H →
          V z = (if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) f (x,z.2)).toReal) z.1) ∧
          U z = (if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) (max f g) (x,z.2)).toReal) z.1) := by
  classical
  intro L Cstar B
  obtain ⟨A,hA,hwait⟩ := upper_main_joint_waiting_projection hn p hW
  refine ⟨A,hA,?_⟩
  intro T hTL hTC a R₀ ha hR₀ I hj q hq hqa hω
  dsimp only
  intro G O ψ θ hG hO hsite
  let h : ℝ := a/A
  have hh : 0 < h := div_pos ha (by linarith)
  have hha : h ≤ a := (div_le_self ha.le (by linarith))
  let r := fun j => PParabolic.intrinsicRadius p.val j (q j) (hq j)
  let E := fun j => T.thetaᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ
    Icc (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j))
  let F := fun j => PParabolic.Capacity.Internal.Necessity.outerRemainder (E j) (r j)
  let K := fun j => PParabolic.Capacity.Internal.Necessity.innerCore (E j) (r j)
  let d := fun j => PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j (q j) (hq j)
  have hgeom (j : ℕ) (hi : j ∈ I) := (hsite j hi).1
  have hψdata (j : ℕ) (hi : j ∈ I) := (hsite j hi).2.1
  have hθdata (j : ℕ) (hi : j ∈ I) := (hsite j hi).2.2.1
  have hψfinite : ∀ j ∈ I, 0 < PParabolic.intrinsicTime j ∧ IsCompact (G j) ∧
      G j ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-(9/2:ℝ)*PParabolic.intrinsicTime j) (-(3/2:ℝ)*PParabolic.intrinsicTime j) ∧
      ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ tsupport (ψ j) ⊆ G j ∧ ∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ h := by
    intro j hi
    refine ⟨(PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p.val j (q j) (hq j)).1,hG j,?_,(hψdata j hi).1,(hψdata j hi).2.2.1,(hψdata j hi).2.2.2.1⟩
    intro z hz
    have hz' := (hgeom j hi).2.2.1 hz
    exact ⟨hz'.1,by linarith [hz'.2.1],by linarith [hz'.2.2]⟩
  have hθfinite : ∀ j ∈ I, 0 < PParabolic.intrinsicTime j ∧ IsCompact (O j) ∧
      O j ⊆ PParabolic.euclideanBall (2*r j) ×ˢ Icc (-(9/2:ℝ)*PParabolic.intrinsicTime j) (-(3/2:ℝ)*PParabolic.intrinsicTime j) ∧
      ContDiff ℝ (⊤ : ℕ∞) (θ j) ∧ tsupport (θ j) ⊆ O j ∧ ∀ z, 0 ≤ θ j z ∧ θ j z ≤ h := by
    intro j hi
    refine ⟨(PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p.val j (q j) (hq j)).1,hO j,?_,(hθdata j hi).1,(hθdata j hi).2.2.1,(hθdata j hi).2.2.2.1⟩
    intro z hz
    have hz' := (hgeom j hi).2.2.2.1 hz
    exact ⟨hz'.1,by linarith [hz'.2.1],by linarith [hz'.2.2]⟩
  obtain ⟨R,hR,b,t₁,t₂,hbt,htt,ht0,hfs,hgs,V,U,hzero,hpin⟩ :=
    PParabolic.Boundary.Internal.Necessity.restoration_source_band_potentials_with_support hn p R₀ h hR₀ hh.le I r PParabolic.intrinsicTime ψ θ G O hψfinite hθfinite
  have hWG := fun j hi => (hsite j hi).2.2.2.1
  have hWsite := hwait T hTL hTC a R₀ ha hR₀ I hj q hq (fun j hi => ⟨hqa j hi,hω j hi⟩) G hG
    (fun j hi => (hgeom j hi).1) (fun j hi => (hψfinite j hi).2.2.1)
    (fun j hi => (hgeom j hi).2.2.2.2) hWG ψ
    (fun j hi => (hψdata j hi).1) (fun j hi => (hψdata j hi).2.2.2.1)
    (fun j hi => (hψdata j hi).2.2.2.2) (fun j hi => (hψdata j hi).2.2.1)
  obtain ⟨bw,sw₁,sw₂,hbw,hsw,hsw0,hsfw,Vw,hVwpin,hVw0,_⟩ := hWsite
  obtain ⟨hfc,hcompactf,hfb,_⟩ := PParabolic.Boundary.Internal.Necessity.remainder_finite_obstacle_common_cylinder
    R₀ h hR₀ hh.le I PParabolic.intrinsicTime ψ G hψfinite
  let hw : ℝ := if I.Nonempty then h else 0
  have hhw : 0 ≤ hw := by dsimp [hw]; split <;> positivity
  have hfbw : ∀ z, 0 ≤ (if hi : I.Nonempty then I.sup' hi ψ else 0) z ∧
      (if hi : I.Nonempty then I.sup' hi ψ else 0) z ≤ hw := by
    intro z
    by_cases hi : I.Nonempty
    · simpa only [hw,if_pos hi] using hfb z
    · simp only [hw,if_neg hi,dif_neg hi,Pi.zero_apply,le_refl,and_self]
  have hVeq := PParabolic.Boundary.Internal.Necessity.restoration_pinned_origin_cross_start hn p h hw hh.le hhw
    _ V Vw hfc hcompactf hfb hfbw b (3*R) t₁ t₂ bw (3*R₀) sw₁ sw₂
    (by have := hR₀.trans hR; positivity) hbt htt ht0 (by positivity) hbw hsw hsw0
    hfs hsfw (fun H z hz => ((hpin H).2 z hz).1) hVwpin
  have hV0 : V (0,0) = 0 := hVeq.trans hVw0
  refine ⟨R,b,t₁,t₂,hR,hbt,htt,ht0,hfs,hgs,V,U,hV0,hzero,?_⟩
  intro H z hz
  exact (hpin H).2 z hz
end Wiener.Necessity
end

public section
noncomputable section
namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Capacity Wiener.Sufficiency Wiener.Comparison Wiener.LocalEnergy.Degenerate
open scoped ENNReal Topology
theorem _root_.PParabolic.Boundary.Internal.Necessity.upper_main_fixed_restore_finite {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (hW : PParabolic.Boundary.Internal.Necessity.RemainderWaitingStatement hn p) :
    let L := PParabolic.Boundary.Necessity.upperMainGrowthScale hn p hW
    let Cstar := PParabolic.Boundary.Necessity.upperMainGrowthThreshold hn p hW
    let B := PParabolic.Boundary.Internal.Necessity.upperMainSourceGrowthCoefficient hn p hW
    ∃ (A : ℝ) (hA : 1 < A) (C : ℝ) (_hC : 0 < C),
    ∀ (T : PParabolic.IntrinsicData n p.val), T.scale = L →
      T.threshold = Cstar →
    ∀ (a R₀ : ℝ) (ha : 0 < a), 0 < R₀ →
    ∀ I : Finset ℕ, (∀ j ∈ I, 1 ≤ j) →
    ∀ (q : ℕ → ℝ) (hq : ∀ j, 0 < q j),
      (∀ j ∈ I, q j < a) →
      (∀ j ∈ I, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < q j) →
    let h := a/A
    let r : ℕ → ℝ := fun j => PParabolic.intrinsicRadius p.val j (q j) (hq j)
    let E : ℕ → Set (PParabolic.Space n × ℝ) := fun j => T.thetaᶜ ∩
      (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j))
    let F := fun j => PParabolic.Capacity.Internal.Necessity.outerRemainder (E j) (r j)
    let K := fun j => PParabolic.Capacity.Internal.Necessity.innerCore (E j) (r j)
    let d := fun j => PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j (q j) (hq j)
    ∀ (G O : ℕ → Set (PParabolic.Space n × ℝ)) (ψ θ : ℕ → PParabolic.Space n × ℝ → ℝ)
      (hG : ∀ j, IsCompact (G j)) (hO : ∀ j, IsCompact (O j)),
    (∀ j ∈ I,
      (F j ⊆ interior (G j) ∧ K j ⊆ interior (O j) ∧
       G j ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-9*PParabolic.intrinsicTime j/2) (-3*PParabolic.intrinsicTime j/2) ∧
       O j ⊆ PParabolic.euclideanBall (2*r j) ×ˢ Icc (-9*PParabolic.intrinsicTime j/2) (-3*PParabolic.intrinsicTime j/2) ∧
       ∃ e : ℝ, 0 < e ∧ ∀ z ∈ G j, e ≤ PParabolic.spatialLength z.1) ∧
      (ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ HasCompactSupport (ψ j) ∧ tsupport (ψ j) ⊆ G j ∧
       (∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ h) ∧
       ∃ V, IsOpen V ∧ F j ⊆ V ∧ EqOn (ψ j) (fun _ => h) V) ∧
      (ContDiff ℝ (⊤ : ℕ∞) (θ j) ∧ HasCompactSupport (θ j) ∧ tsupport (θ j) ⊆ O j ∧
       (∀ z, 0 ≤ θ j z ∧ θ j z ≤ h) ∧
       (∃ V, IsOpen V ∧ K j ⊆ V ∧ EqOn (θ j) (fun _ => h) V) ∧
       ∀ z ∈ tsupport (θ j), z.2 < -PParabolic.intrinsicTime j) ∧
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
          2*Cstar * q j * (r j)^n) →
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
      ∀ j ∈ I, q j * (r j)^n =
        (q j)^(((n:ℝ)*(p.val.val-2)+p.val.val)/p.val.val) *
          (PParabolic.intrinsicTime j)^((n:ℝ)/p.val.val) := by
  classical
  intro L Cstar B
  obtain ⟨C₀,hC₀,htelescope⟩ := PParabolic.Boundary.Internal.Necessity.restoration_pinned_finite_telescope hn p
  obtain ⟨A,hA,hsource⟩ := Wiener.Necessity.upper_main_fixed_finite_obstacles_waiting hn p hW
  let ell : ℝ := (n:ℝ)*(p.val.val-2)+p.val.val
  have hp0 : 0 < p.val.val := by linarith [p.property]
  have hdiff : 0 < p.val.val-2 := sub_pos.mpr p.property
  have hell : 0 < ell := by dsimp [ell]; positivity
  let D : ℝ := (2*PParabolic.Boundary.Necessity.upperMainGrowthThreshold hn p hW)^(p.val.val/ell)
  have hD : 0 < D := Real.rpow_pos_of_pos (mul_pos (by norm_num) (Wiener.Necessity.upperMainSourceGrowthThreshold_pos hn p hW)) _
  let C : ℝ := C₀*D
  refine ⟨A,hA,C,mul_pos hC₀ hD,?_⟩
  intro T hTL hTC a R₀ ha hR₀ I hj q hq hqa hω
  dsimp only
  intro G O ψ θ hG hO hsite
  let h : ℝ := a/A
  have hh : 0 < h := div_pos ha (by linarith)
  let r := fun j => PParabolic.intrinsicRadius p.val j (q j) (hq j)
  obtain ⟨R,b,t₁,t₂,hR,hbt,htt,ht0,hfs,hgs,V,U,hV0,hzero,hpin⟩ :=
    hsource T hTL hTC a R₀ ha hR₀ I hj q hq hqa hω G O ψ θ hG hO hsite
  let f : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψ else 0
  let g : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI θ else 0
  have hψfinite : ∀ j ∈ I, 0 < PParabolic.intrinsicTime j ∧ IsCompact (G j) ∧
      G j ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-(9/2:ℝ)*PParabolic.intrinsicTime j) (-(3/2:ℝ)*PParabolic.intrinsicTime j) ∧
      ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ tsupport (ψ j) ⊆ G j ∧ ∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ h := by
    intro j hi
    refine ⟨(PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p.val j (q j) (hq j)).1,hG j,?_,(hsite j hi).2.1.1,(hsite j hi).2.1.2.2.1,(hsite j hi).2.1.2.2.2.1⟩
    intro z hz
    have ht := (hsite j hi).1.2.2.1 hz
    exact ⟨ht.1,by linarith [ht.2.1],by linarith [ht.2.2]⟩
  obtain ⟨hfc,hfcompact,hfb,_hdom,_hempty,_b,_t₁,_t₂,_hb,_ht,_hend,_hs⟩ :=
    PParabolic.Boundary.Internal.Necessity.remainder_finite_obstacle_common_cylinder R₀ h hR₀ hh.le I PParabolic.intrinsicTime ψ G hψfinite
  have hθcompact : ∀ j ∈ I, HasCompactSupport (θ j) := fun j hi => (hsite j hi).2.2.1.2.1
  have hθsg (j : ℕ) (hi : j ∈ I) : tsupport (θ j) ⊆ tsupport g := by
    apply closure_mono
    intro z hz
    have hI : I.Nonempty := ⟨j,hi⟩
    have hjg : θ j z ≤ g z := by
      simp only [g,dif_pos hI,Finset.sup'_apply]
      exact Finset.le_sup' (fun j => θ j z) hi
    have hjpos : 0 < θ j z := lt_of_le_of_ne ((hsite j hi).2.2.1.2.2.2.1 z).1 (Ne.symm hz)
    exact ne_of_gt (hjpos.trans_le hjg)
  have hθdata : ∀ j ∈ I, Continuous (θ j) ∧
      (∀ z, 0 ≤ θ j z ∧ θ j z ≤ h) ∧
      tsupport (θ j) ⊆ PParabolic.euclideanBall (3*R) ×ˢ Icc t₁ t₂ ∧
      0 < PParabolic.intrinsicTime j ∧ ∀ z ∈ tsupport (θ j), z.2 < -PParabolic.intrinsicTime j := by
    intro j hi
    exact ⟨(hsite j hi).2.2.1.1.continuous,(hsite j hi).2.2.1.2.2.2.1,
      (hθsg j hi).trans hgs,(PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p.val j (q j) (hq j)).1,(hsite j hi).2.2.1.2.2.2.2.2⟩
  have htel := htelescope h b (3*R) t₁ t₂ hh (by have := hR₀.trans hR; positivity) hbt htt ht0
    I PParabolic.intrinsicTime f θ hfc hfcompact hfb hfs hθcompact hθdata V U hV0
    (fun H z hz => (hpin H z hz).1) (fun H z hz => (hpin H z hz).2)
  let cost : ℕ → ℝ := fun j => if hi : j ∈ I then
    (PParabolic.wholeSpaceCapacity hn p (tsupport (θ j)) h (hθcompact j hi) hh).toReal^(p.val.val/ell) *
      (PParabolic.intrinsicTime j)^(-(n:ℝ)/ell) else 0
  let sourceCost : ℕ → ℝ := fun j => (q j * (r j)^n)^(p.val.val/ell) *
    (PParabolic.intrinsicTime j)^(-(n:ℝ)/ell)
  have hcost (j : ℕ) (hi : j ∈ I) : cost j ≤ D * sourceCost j := by
    obtain ⟨hOQ,hmono,hfinite⟩ := (hsite j hi).2.2.2.2
    have hsupportCap := PParabolic.Boundary.Internal.Necessity.restoration_core_cutoff_support_capacity hn p h (PParabolic.intrinsicTime j) hh
      (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p.val j (q j) (hq j)).1 (O j) (hO j) (θ j) (hθcompact j hi)
      (hsite j hi).2.2.1.2.2.1
      (fun z hz => ⟨mem_univ _,((hsite j hi).1.2.2.2.1 hz).2⟩)
    have hcap : (PParabolic.wholeSpaceCapacity hn p (tsupport (θ j)) h (hθcompact j hi) hh).toReal ≤
        2*PParabolic.Boundary.Necessity.upperMainGrowthThreshold hn p hW * q j * (r j)^n := hsupportCap.trans (hmono.trans hfinite)
    have hpow := Real.rpow_le_rpow ENNReal.toReal_nonneg hcap (le_of_lt (div_pos hp0 hell))
    have hqmass : 0 ≤ q j * (r j)^n := by
      have hr : 0 < r j := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p.val j (q j) (hq j)).2.1
      exact mul_nonneg (hq j).le (pow_nonneg hr.le _)
    have heq : (2*PParabolic.Boundary.Necessity.upperMainGrowthThreshold hn p hW * q j * (r j)^n)^(p.val.val/ell) =
        D * (q j * (r j)^n)^(p.val.val/ell) := by
      rw [show 2*PParabolic.Boundary.Necessity.upperMainGrowthThreshold hn p hW * q j * (r j)^n =
        (2*PParabolic.Boundary.Necessity.upperMainGrowthThreshold hn p hW)*(q j*(r j)^n) by ring,
        Real.mul_rpow (by positivity [Wiener.Necessity.upperMainSourceGrowthThreshold_pos hn p hW]) hqmass]
    have hcost' := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (le_of_lt (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p.val j (q j) (hq j)).1) (-(n:ℝ)/ell))
    rw [heq] at hcost'
    simpa only [cost,dif_pos hi,sourceCost,mul_assoc] using hcost'
  have hsum : (∑ j ∈ I, cost j) ≤ D * ∑ j ∈ I, sourceCost j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hcost
  have hbound : U (0,0) ≤ C * ∑ j ∈ I, sourceCost j := by
    calc
      U (0,0) ≤ C₀ * ∑ j ∈ I, cost j := htel
      _ ≤ C₀ * (D * ∑ j ∈ I, sourceCost j) := mul_le_mul_of_nonneg_left hsum hC₀.le
      _ = C * ∑ j ∈ I, sourceCost j := by dsimp [C]; ring
  have hpower (j : ℕ) (_hi : j ∈ I) := PParabolic.Boundary.Internal.Necessity.restoration_source_radius_power_identities n j p.val p.property (q j) (hq j)
  have hsumEq : (∑ j ∈ I, sourceCost j) = ∑ j ∈ I, q j := by
    apply Finset.sum_congr rfl
    intro j hi
    exact (hpower j hi).2
  refine ⟨R,b,t₁,t₂,hR,hbt,htt,ht0,hfs,hgs,V,U,hV0,hzero,hpin,hbound,?_,?_⟩
  · change C * (∑ j ∈ I, sourceCost j) = C * ∑ j ∈ I, q j
    rw [hsumEq]
  · intro j hi
    exact (hpower j hi).1
end Wiener.Necessity
end

public section
noncomputable section
namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Capacity Wiener.Sufficiency Wiener.Comparison Wiener.LocalEnergy.Degenerate
open scoped ENNReal Topology

/-- A fixed pair of source obstacle families works for all finite prefixes. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.upper_main_restore_cores_fixed_family {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) :
    let L := PParabolic.Boundary.Necessity.upperMainGrowthScale hn p (PParabolic.Boundary.Necessity.remainder_waiting_to_staged_statement hn p)
    let Cstar := PParabolic.Boundary.Necessity.upperMainGrowthThreshold hn p (PParabolic.Boundary.Necessity.remainder_waiting_to_staged_statement hn p)
    let B := PParabolic.Boundary.Internal.Necessity.upperMainSourceGrowthCoefficient hn p (PParabolic.Boundary.Necessity.remainder_waiting_to_staged_statement hn p)
    ∃ (A : ℝ) (hA : 1 < A) (C : ℝ) (_hC : 0 < C),
    ∀ (T : PParabolic.IntrinsicData n p.val), T.scale = L → T.threshold = Cstar →
    ∀ (a R₀ : ℝ) (ha : 0 < a), 0 < R₀ →
    ∀ N : ℕ, 1 ≤ N → ∀ (q : ℕ → ℝ) (hq : ∀ j, 0 < q j),
    (∀ j, N ≤ j → q j < a) →
    (∀ j, N ≤ j → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < q j) →
    let h := a/A
    let r : ℕ → ℝ := fun j => PParabolic.intrinsicRadius p.val j (q j) (hq j)
    let E : ℕ → Set (PParabolic.Space n × ℝ) := fun j => T.thetaᶜ ∩
      (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j))
    let F := fun j => PParabolic.Capacity.Internal.Necessity.outerRemainder (E j) (r j)
    let K := fun j => PParabolic.Capacity.Internal.Necessity.innerCore (E j) (r j)
    let d := fun j => PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j (q j) (hq j)
    let Valid := fun (G O : ℕ → Set (PParabolic.Space n × ℝ)) (ψ θ : ℕ → PParabolic.Space n × ℝ → ℝ)
      (hG : ∀ j, IsCompact (G j)) (hO : ∀ j, IsCompact (O j)) =>
    (∀ j, N ≤ j →
      (F j ⊆ interior (G j) ∧ K j ⊆ interior (O j) ∧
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
    (∃ (G O : ℕ → Set (PParabolic.Space n × ℝ)) (ψ θ : ℕ → PParabolic.Space n × ℝ → ℝ)
      (hG : ∀ j, IsCompact (G j)) (hO : ∀ j, IsCompact (O j)), Valid G O ψ θ hG hO) ∧
    ∀ (G O : ℕ → Set (PParabolic.Space n × ℝ)) (ψ θ : ℕ → PParabolic.Space n × ℝ → ℝ)
      (hG : ∀ j, IsCompact (G j)) (hO : ∀ j, IsCompact (O j)),
      Valid G O ψ θ hG hO → ∀ m : ℕ, N ≤ m →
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
      max f g = (if hI : I.Nonempty then I.sup' hI (fun j => max (ψ j) (θ j)) else 0) := by
  classical
  let hW := PParabolic.Boundary.Necessity.remainder_waiting_to_staged_statement hn p
  intro L Cstar B
  obtain ⟨A,hA,C,hC,hmain⟩ := PParabolic.Boundary.Internal.Necessity.upper_main_fixed_restore_finite hn p hW
  refine ⟨A,hA,C,hC,?_⟩
  intro T hTL hTC a R₀ ha hR₀ N hN q hq hqa hω
  dsimp only
  let h : ℝ := a/A
  have hh : 0 < h := div_pos ha (by linarith)
  have hha : h ≤ a := div_le_self ha.le (by linarith)
  let r := fun j => PParabolic.intrinsicRadius p.val j (q j) (hq j)
  let E := fun j => T.thetaᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ
    Icc (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j))
  let F := fun j => PParabolic.Capacity.Internal.Necessity.outerRemainder (E j) (r j)
  let K := fun j => PParabolic.Capacity.Internal.Necessity.innerCore (E j) (r j)
  let d := fun j => PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j (q j) (hq j)
  constructor
  · have hex (i : {j // N ≤ j}) := PParabolic.Boundary.Internal.Necessity.upper_main_source_cutoff_pair hn p hW T hTL hTC a h R₀ ha hh hha hR₀
      i.val (le_trans hN i.property) (q i.val) (hq i.val) (hqa i.val i.property) (hω i.val i.property)
    choose G₀ O₀ ψ₀ θ₀ hG₀ hO₀ hOQ₀ hsite₀ using hex
    let G : ℕ → Set (PParabolic.Space n × ℝ) := fun j => if hj : N ≤ j then G₀ ⟨j,hj⟩ else ∅
    let O : ℕ → Set (PParabolic.Space n × ℝ) := fun j => if hj : N ≤ j then O₀ ⟨j,hj⟩ else ∅
    let ψ : ℕ → PParabolic.Space n × ℝ → ℝ := fun j => if hj : N ≤ j then ψ₀ ⟨j,hj⟩ else 0
    let θ : ℕ → PParabolic.Space n × ℝ → ℝ := fun j => if hj : N ≤ j then θ₀ ⟨j,hj⟩ else 0
    have hG : ∀ j, IsCompact (G j) := by
      intro j
      by_cases hi : N ≤ j
      · simpa only [G,dif_pos hi] using hG₀ ⟨j,hi⟩
      · simp only [G,dif_neg hi,isCompact_empty]
    have hO : ∀ j, IsCompact (O j) := by
      intro j
      by_cases hi : N ≤ j
      · simpa only [O,dif_pos hi] using hO₀ ⟨j,hi⟩
      · simp only [O,dif_neg hi,isCompact_empty]
    refine ⟨G,O,ψ,θ,hG,hO,?_⟩
    intro j hi
    have hs := hsite₀ ⟨j,hi⟩
    rcases hs with ⟨hFG,hKO,hGB,hOB,hfar,hψs,hθs,hψc,hθc,hψsub,hθsub,hψb,hθb,hψnear,hθnear,_hθtime,hgrowth,hchain⟩
    refine ⟨?_,?_,?_,?_,?_⟩
    · simpa only [G,O,dif_pos hi,F,K,E,r] using And.intro hFG (And.intro hKO (And.intro hGB (And.intro hOB hfar)))
    · simpa only [ψ,G,dif_pos hi,F,E,r] using And.intro hψs (And.intro hψc (And.intro hψsub (And.intro hψb hψnear)))
    · simpa only [θ,O,dif_pos hi,K,E,r] using And.intro hθs (And.intro hθc (And.intro hθsub (And.intro hθb hθnear)))
    · simpa only [G,dif_pos hi] using hgrowth
    · refine ⟨?_,?_⟩
      · simpa only [O,dif_pos hi,d] using hOQ₀ ⟨j,hi⟩
      · simpa only [O,dif_pos hi,d,r] using hchain
  · intro G O ψ θ hG hO hsite m _hm
    let I := Finset.Icc N m
    have hj : ∀ j ∈ I, 1 ≤ j := by
      intro j hi
      exact le_trans hN (Finset.mem_Icc.mp hi).1
    have hqa' : ∀ j ∈ I, q j < a := by
      intro j hi
      exact hqa j (Finset.mem_Icc.mp hi).1
    have hω' : ∀ j ∈ I, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < q j := by
      intro j hi
      exact hω j (Finset.mem_Icc.mp hi).1
    obtain ⟨R,b,t₁,t₂,hR,hbt,htt,ht0,hfs,hgs,V,U,hV0,hzero,hpin,hbound,hsumeq,hpower⟩ :=
      hmain T hTL hTC a R₀ ha hR₀ I hj q hq hqa' hω' G O ψ θ hG hO
        (by
          intro j hi
          have hs := hsite j (Finset.mem_Icc.mp hi).1
          have ht : ∀ z ∈ tsupport (θ j), z.2 < -PParabolic.intrinsicTime j := by
            intro z hz
            have hzO := hs.2.2.1.2.2.1 hz
            have hzT := (hs.1.2.2.2.1 hzO).2.2
            have hsj : 0 < PParabolic.intrinsicTime j := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p.val j (q j) (hq j)).1
            linarith
          exact ⟨hs.1,hs.2.1,⟨hs.2.2.1.1,hs.2.2.1.2.1,hs.2.2.1.2.2.1,
            hs.2.2.1.2.2.2.1,hs.2.2.1.2.2.2.2,ht⟩,hs.2.2.2⟩)
    refine ⟨R,b,t₁,t₂,hR,hbt,htt,ht0,hfs,hgs,V,U,hV0,hzero,hpin,hbound,hsumeq,hpower,?_⟩
    change max (if hi : I.Nonempty then I.sup' hi ψ else 0)
      (if hi : I.Nonempty then I.sup' hi θ else 0) =
      (if hi : I.Nonempty then I.sup' hi (fun j => max (ψ j) (θ j)) else 0)
    by_cases hi : I.Nonempty
    · simp only [dif_pos hi]
      exact PParabolic.Boundary.Internal.Necessity.restoration_paired_max_identity I hi ψ θ
    · simp only [dif_neg hi]
      funext z
      change max (0 : ℝ) 0 = 0
      exact max_self 0
end Wiener.Necessity
end
