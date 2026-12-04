/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.WholeSpace.WholeSpaceOuterContinuityGrowth
public import PParabolic.Capacity.Infrastructure.Necessity.CoreRemainderDecomposition
public import PParabolic.Boundary.Necessity.CylinderCompactPotentialEnergyBudgetPinned
public import PParabolic.Capacity.Infrastructure.Necessity.GrowthNormalization
import PParabolic.Boundary.Necessity.CylinderCapacitySource
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.Capacity
open scoped ENNReal Topology
namespace Wiener.Necessity

/-- The cylinder-capacity bound for the actual outer remainder in its source
time band. -/
private theorem core_remainder_large_radius_cylinder_capacity_use
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
 :
    ∃ C : ℝ, 0 < C ∧ ∀ (Θ : Set (PParabolic.Space n × ℝ)), IsOpen Θ →
      ∀ R₀ s ρ a R : ℝ, 0 < R₀ → 0 < s → ∀ (ha : 0 < a), 0 < R →
      let Ej : Set (PParabolic.Space n × ℝ) := Θᶜ ∩
        ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R₀} ×ˢ Icc (-4*s) (-2*s))
      let Fj := PParabolic.Capacity.Internal.Necessity.outerRemainder Ej ρ
      let K := Fj ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R} ×ˢ univ)
      ∃ hK : IsCompact K,
        (PParabolic.wholeSpaceCapacity hn ⟨p,hp⟩ K a hK ha).toReal ≤
          C * (a * R ^ (n:ℝ) + a ^ (p.val-1) * s * R ^ ((n:ℝ)-p.val)) := by
  classical
  obtain ⟨C,hC,hstage⟩ := PParabolic.parabolicCapacity_cylinder_le hn p hp
  refine ⟨2*C, by positivity, ?_⟩
  intro Θ hΘ R₀ s ρ a R hR₀ hs ha hR Ej Fj K
  have hball (R' : ℝ) (hR' : 0 < R') :
      IsCompact {x : PParabolic.Space n | PParabolic.spatialLength x ≤ R'} := by
    rw [← PParabolic.Capacity.Internal.Capacity.closure_euclideanBall_source R' hR']
    exact (PParabolic.Analysis.isBounded_euclideanBall (n := n) R').isCompact_closure
  have hcont : Continuous (fun z : PParabolic.Space n × ℝ => PParabolic.spatialLength z.1) := by
    have hx : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
      simpa only [PParabolic.Analysis.spatialLength_eq_norm,PParabolic.HilbertVec.ofVecL_apply] using
        (PParabolic.HilbertVec.ofVecL n).continuous.norm
    exact hx.comp continuous_fst
  have hEj : IsCompact Ej := by
    apply ((hball R₀ hR₀).prod isCompact_Icc).of_isClosed_subset
    · exact hΘ.isClosed_compl.inter ((hball R₀ hR₀).isClosed.prod isClosed_Icc)
    · exact inter_subset_right
  have hFj : IsCompact Fj := by
    exact hEj.inter_right (isClosed_le continuous_const hcont)
  have hK : IsCompact K := by
    apply hFj.inter_right
    exact ((hball R hR).isClosed.prod isClosed_univ)
  let S : Set (PParabolic.Space n × ℝ) := {x : PParabolic.Space n | PParabolic.spatialLength x ≤ R} ×ˢ Icc (-4*s) (-2*s)
  have hS : IsCompact S := (hball R hR).prod isCompact_Icc
  have hKS : K ⊆ S := by
    intro z hz
    exact ⟨hz.2.1, hz.1.1.2.2⟩
  have hSband : S ⊆ univ ×ˢ Ioo (-4*s-1) (-2*s+1) := by
    intro z hz
    exact ⟨mem_univ _, by constructor <;> linarith [hz.2.1,hz.2.2]⟩
  have hmono := PParabolic.Capacity.Internal.Necessity.wholeSpaceCompactCapacity_subset_from_outer hn ⟨p,hp⟩ a ha
    (-4*s-1) (-2*s+1) K S hK hS hSband hKS
  have hSfin := (PParabolic.Capacity.Internal.Necessity.wholeSpaceCompactCapacity_source hn ⟨p,hp⟩ S a hS ha).2.2.ne
  have hmonoreal : (PParabolic.wholeSpaceCapacity hn ⟨p,hp⟩ K a hK ha).toReal ≤
      (PParabolic.wholeSpaceCapacity hn ⟨p,hp⟩ S a hS ha).toReal :=
    ENNReal.toReal_mono hSfin hmono
  obtain ⟨d, _hdR, _hdb, _hdc, hda, hdK, _hdfin, _hdbound, _hwfin, hwbound⟩ :=
    hstage R (2*s) a (-4*s-1) (-4*s) (-2*s+1)
      hR (by linarith) ha (by linarith) (by linarith)
  have hdS : d.compactSet = S := by
    rw [hdK]
    dsimp [S]
    congr 2
    ring
  have hsum : 0 ≤ a * R ^ (n:ℝ) := mul_nonneg ha.le (Real.rpow_nonneg hR.le _)
  have hother : 0 ≤ a ^ (p.val-1) * s * R ^ ((n:ℝ)-p.val) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg ha.le _) hs.le) (Real.rpow_nonneg hR.le _)
  refine ⟨hK, hmonoreal.trans ?_⟩
  have ht : (PParabolic.wholeSpaceCapacity hn ⟨p,hp⟩ S a hS ha).toReal ≤
      C * (a * R ^ (n:ℝ) + a ^ (p.val-1) * (2*s) * R ^ ((n:ℝ)-p.val)) := by
    simpa only [hdS, hda, Real.rpow_natCast, mul_assoc] using hwbound
  have hC' : 0 ≤ C := hC.le
  nlinarith
/-- The intrinsic threshold yields the two large-radius comparisons. -/
private theorem large_radius_threshold_power_comparisons
    (n : ℕ) (p a s R : ℝ) (hp : 2 < p) (ha : 0 < a) (hs : 0 < s) (hR : 0 < R)
    (hthreshold : a ^ ((p-2)/p) * s ^ (1/p) ≤ R) :
    a ^ (p-2) * s ≤ R ^ p ∧
    a ^ (p-1) * s * R ^ ((n:ℝ)-p) ≤ a * R ^ (n:ℝ) ∧
    a * R ^ (n:ℝ) ≤ R ^ ((n:ℝ)+p/(p-2)) * s ^ (-(1/(p-2))) := by
  have hp0 : 0 < p := by linarith
  have hpm : 0 < p-2 := by linarith
  have he1 : ((p-2)/p)*p = p-2 := by field_simp
  have he2 : (1/p)*p = 1 := by field_simp
  have hraise := Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg ha.le _)
    (Real.rpow_nonneg hs.le _)) hthreshold hp0.le
  have hbase : (a ^ ((p-2)/p) * s ^ (1/p)) ^ p = a ^ (p-2) * s := by
    rw [Real.mul_rpow (Real.rpow_nonneg ha.le _) (Real.rpow_nonneg hs.le _),
      ← Real.rpow_mul ha.le, ← Real.rpow_mul hs.le, he1, he2, Real.rpow_one]
  rw [hbase] at hraise
  have haexp : a ^ (p-1) = a ^ (p-2) * a := by
    calc
      a ^ (p-1) = a ^ ((p-2)+1) := by congr 1; ring
      _ = a ^ (p-2) * a := by rw [Real.rpow_add ha,Real.rpow_one]
  have hRexp : R ^ ((n:ℝ)-p) = R ^ (n:ℝ) / R ^ p := Real.rpow_sub hR _ _
  have hRp : 0 < R ^ p := Real.rpow_pos_of_pos hR _
  have hsecond : a ^ (p-1) * s * R ^ ((n:ℝ)-p) ≤ a * R ^ (n:ℝ) := by
    rw [haexp,hRexp]
    have hratio : a ^ (p-2) * s / R ^ p ≤ 1 := (div_le_one hRp).2 hraise
    have hh := mul_le_mul_of_nonneg_left hratio
      (mul_nonneg ha.le (Real.rpow_nonneg hR.le (n:ℝ)))
    calc
      a ^ (p-2) * a * s * (R ^ (n:ℝ) / R ^ p) =
          (a * R ^ (n:ℝ)) * (a ^ (p-2) * s / R ^ p) := by ring
      _ ≤ a * R ^ (n:ℝ) := by simpa using hh
  have hdiv : a ^ (p-2) ≤ R ^ p / s := (le_div_iff₀ hs).2 (by nlinarith [hraise])
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg ha.le _) hdiv (by positivity : 0 ≤ 1/(p-2))
  have haone : (a ^ (p-2)) ^ (1/(p-2)) = a := by
    rw [← Real.rpow_mul ha.le]
    have he : (p-2)*(1/(p-2))=1 := by field_simp
    rw [he,Real.rpow_one]
  have hrhs : (R ^ p / s) ^ (1/(p-2)) = R ^ (p/(p-2)) * s ^ (-(1/(p-2))) := by
    rw [Real.div_rpow (Real.rpow_nonneg hR.le _) hs.le, ← Real.rpow_mul hR.le,
      Real.rpow_neg hs.le]
    have he : p * (1/(p-2)) = p/(p-2) := by ring
    rw [he]
    ring
  rw [haone,hrhs] at hpow
  have hmul := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hR.le (n:ℝ))
  refine ⟨hraise,hsecond,?_⟩
  rw [Real.rpow_add hR]
  simpa only [mul_comm,mul_left_comm,mul_assoc] using hmul

/-- The large-radius remainder estimate, including the cylinder-capacity
    use and both intrinsic power comparisons, with one structural constant. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.core_remainder_large_radius_source
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
 :
    ∃ C B₀ : ℝ, 0 < C ∧ B₀ = 2*C ∧
      ∀ (Θ : Set (PParabolic.Space n × ℝ)), IsOpen Θ →
      ∀ R₀ s ρ a R : ℝ, 0 < R₀ → 0 < s → ∀ (ha : 0 < a), 0 < R →
      a ^ ((p.val-2)/p.val) * s ^ (1/p.val) ≤ R →
      let Ej : Set (PParabolic.Space n × ℝ) := Θᶜ ∩
        ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R₀} ×ˢ Icc (-4*s) (-2*s))
      let Fj := PParabolic.Capacity.Internal.Necessity.outerRemainder Ej ρ
      let K := Fj ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R} ×ˢ univ)
      ∃ hK : IsCompact K,
        (PParabolic.wholeSpaceCapacity hn ⟨p,hp⟩ K a hK ha).toReal ≤
          C * (a * R ^ (n:ℝ) + a ^ (p.val-1) * s * R ^ ((n:ℝ)-p.val)) ∧
        a ^ (p.val-2) * s ≤ R ^ p.val ∧
        a ^ (p.val-1) * s * R ^ ((n:ℝ)-p.val) ≤ a * R ^ (n:ℝ) ∧
        a * R ^ (n:ℝ) ≤ R ^ ((n:ℝ)+p.val/(p.val-2)) * s ^ (-(1/(p.val-2))) ∧
        (PParabolic.wholeSpaceCapacity hn ⟨p,hp⟩ K a hK ha).toReal ≤
          B₀ * (R ^ ((n:ℝ)+p.val/(p.val-2)) * s ^ (-(1/(p.val-2)))) := by
  obtain ⟨C,hC,huse⟩ := Wiener.Necessity.core_remainder_large_radius_cylinder_capacity_use hn p hp
  refine ⟨C,2*C,hC,rfl,?_⟩
  intro Θ hΘ R₀ s ρ a R hR₀ hs ha hR hthreshold Ej Fj K
  obtain ⟨hK,hcap⟩ := huse Θ hΘ R₀ s ρ a R hR₀ hs ha hR
  obtain ⟨hscale,hsecond,hfirst⟩ :=
    Wiener.Necessity.large_radius_threshold_power_comparisons n p.val a s R hp ha hs hR hthreshold
  refine ⟨hK,hcap,hscale,hsecond,hfirst,?_⟩
  have hsum := mul_le_mul_of_nonneg_left (add_le_add_left hsecond (a * R ^ (n:ℝ))) hC.le
  have htarget := mul_le_mul_of_nonneg_left hfirst (show 0 ≤ 2*C by positivity)
  calc
    (PParabolic.wholeSpaceCapacity hn ⟨p,hp⟩ K a hK ha).toReal ≤
        C * (a * R ^ (n:ℝ) + a ^ (p.val-1) * s * R ^ ((n:ℝ)-p.val)) := hcap
    _ ≤ (2*C) * (a * R ^ (n:ℝ)) := by nlinarith [hsum]
    _ ≤ (2*C) * (R ^ ((n:ℝ)+p.val/(p.val-2)) * s ^ (-(1/(p.val-2)))) := htarget

end Wiener.Necessity
end
