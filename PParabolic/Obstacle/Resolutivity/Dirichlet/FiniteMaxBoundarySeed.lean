/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Supersolutions.Classes
public import PParabolic.Supersolutions.Explicit.BottomPowerBarriers
import PParabolic.Analysis.LipschitzBoundary
public import PParabolic.Elliptic.EllipticBoundaryCaps
import PParabolic.Equation.Weak.OpenDomain
import PParabolic.Dirichlet.BoxUnion.FiniteMaxCylinderContinuity
import PParabolic.Dirichlet.Resolutivity.Dirichlet.IntervalUnionBoundaryCaps
import PParabolic.Obstacle.Resolutivity.Dirichlet.PoissonFluxCapacityBound
import PParabolic.Dirichlet.BoxUnion.IntervalUnions
import PParabolic.Dirichlet.BoxUnion.ErealData
import PParabolic.Equation.Weak.ContinuousSubsolutionMaximum
import PParabolic.Dirichlet.LipschitzCylinder.ContinuousDirichlet.StrictCap
import PParabolic.Supersolutions.Majorants
import PParabolic.Supersolutions.CompactBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import PParabolic.Obstacle.Penalty.ContinuousObstacleSource
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
namespace Wiener.Resolutivity.Dirichlet


/-- The empty-cylinder branch and compact lower-bound data for the boundary
comparison. The lower bound is for the extended-real superparabolic function. -/
private theorem db_dc2_global_lower_bound {n N : ℕ} (_hn : 1 ≤ n) (p : PParabolic.Exponent)
    (lo hi : Fin N → PParabolic.Space n)
    (_hbox : ∀ j i, lo j i < hi j i)
    (_hfaces : ∀ i, Function.Injective (fun q : Fin N × Bool =>
      if q.2 then hi q.1 i else lo q.1 i))
    (a b : ℝ) (hab : a < b)
    (U : Set (PParabolic.Space n × ℝ)) (_hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → EReal)
    (hu : PParabolic.IsSuperparabolic p U u)
    (hUclosure : closure
      ((⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Ioo a b) ⊆ U)
    (h : PParabolic.Space n × ℝ → ℝ)
    (horder : ∀ z ∈
      ((closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ {a}) ∪
        (frontier (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b)),
      (h z : EReal) ≤ u z)
    (δ : ℝ) (hδ : 0 < δ) :
    let D : Set (PParabolic.Space n) := ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)
    let K : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo a b
    let P : Set (PParabolic.Space n × ℝ) :=
      (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)
    let C : Set (PParabolic.Space n × ℝ) := closure K
    (D = ∅ → K = ∅ ∧ P = ∅ ∧
      ∃ v0 : PParabolic.Space n × ℝ → ℝ, v0 = (fun _ => 0) ∧ ContinuousOn v0 C) ∧
    (D.Nonempty → ∃ m : ℝ,
      (m : EReal) < sInf (u '' C) ∧ ∀ z ∈ C, (m : EReal) < u z) ∧
    (∀ z ∈ P,
      ((h z - δ / 2 : ℝ) : EReal) < u z ∧
      (z.1 ∈ frontier D ∨ (z.1 ∈ D ∧ z.2 = a))) := by
  classical
  dsimp only
  let D : Set (PParabolic.Space n) := ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)
  let K : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo a b
  let P : Set (PParabolic.Space n × ℝ) :=
    (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)
  let C : Set (PParabolic.Space n × ℝ) := closure K
  have hDopen : IsOpen D := isOpen_iUnion (fun j =>
    PParabolic.Equation.Internal.Comparison.spatialBox_isOpen (lo j) (hi j))
  have hclosure : C = closure D ×ˢ Icc a b := by
    dsimp [C, K]
    rw [closure_prod_eq, closure_Ioo hab.ne]
  have hboxcompact (j : Fin N) :
      IsCompact (closure (PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j))) :=
    PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact (lo j) (hi j)
  have hboxescompact : IsCompact
      (⋃ j, closure (PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j))) :=
    isCompact_iUnion hboxcompact
  have hDsubset : D ⊆ ⋃ j, closure (PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) := by
    intro x hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨j, subset_closure hj⟩
  have hDclosureSubset : closure D ⊆
      ⋃ j, closure (PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) :=
    closure_minimal hDsubset hboxescompact.isClosed
  have hDcompact : IsCompact (closure D) :=
    hboxescompact.of_isClosed_subset isClosed_closure hDclosureSubset
  have hCcompact : IsCompact C := by
    rw [hclosure]
    exact hDcompact.prod isCompact_Icc
  have hempty : D = ∅ → K = ∅ ∧ P = ∅ ∧
      ∃ v0 : PParabolic.Space n × ℝ → ℝ, v0 = (fun _ => 0) ∧ ContinuousOn v0 C := by
    intro hD
    refine ⟨?_, ?_, ?_⟩
    · simp [K, hD]
    · simp [P, hD]
    · refine ⟨fun _ => 0, rfl, ?_⟩
      simp [C, K, hD]
  have hlower : D.Nonempty → ∃ m : ℝ,
      (m : EReal) < sInf (u '' C) ∧ ∀ z ∈ C, (m : EReal) < u z := by
    intro _
    have hCU : C ⊆ U := by
      simpa [C, K, D] using hUclosure
    obtain ⟨m0, hm0⟩ := PParabolic.Supersolutions.Internal.Comparison.superparabolic_compact_strict_lower_bound
      p U C u hu hCcompact hCU
    have hm0inf : (m0 : EReal) ≤ sInf (u '' C) := by
      apply le_sInf
      intro q hq
      change ∃ z ∈ C, u z = q at hq
      rcases hq with ⟨z, hzC, rfl⟩
      exact (hm0 z hzC).le
    let m : ℝ := m0 - 1
    have hreal : m < m0 := by dsimp [m]; linarith
    have hcoe : (m : EReal) < (m0 : EReal) := EReal.coe_lt_coe_iff.mpr hreal
    refine ⟨m, hcoe.trans_le hm0inf, ?_⟩
    intro z hz
    exact hcoe.trans (hm0 z hz)
  have hboundary : ∀ z ∈ P,
      ((h z - δ / 2 : ℝ) : EReal) < u z ∧
        (z.1 ∈ frontier D ∨ (z.1 ∈ D ∧ z.2 = a)) := by
    intro z hz
    have hzu : (h z : EReal) ≤ u z := horder z hz
    have hreal : h z - δ / 2 < h z := by linarith
    have hstrict : ((h z - δ / 2 : ℝ) : EReal) < u z :=
      (EReal.coe_lt_coe_iff.mpr hreal).trans_le hzu
    have hclass : z.1 ∈ frontier D ∨ (z.1 ∈ D ∧ z.2 = a) := by
      rcases Set.mem_or_mem_of_mem_union hz with hbottom | hlateral
      · rcases Set.mem_prod.mp hbottom with ⟨hxcl, ht⟩
        have hta : z.2 = a := by simpa using ht
        by_cases hxD : z.1 ∈ D
        · exact Or.inr ⟨hxD, hta⟩
        · have hfront : z.1 ∈ closure D \ D := ⟨hxcl, hxD⟩
          rw [← hDopen.frontier_eq] at hfront
          exact Or.inl hfront
      · exact Or.inl hlateral.1
    exact ⟨hstrict, hclass⟩
  exact ⟨hempty, hlower, hboundary⟩

/-- The bottom-point seed, with its radial distributional identity and source parameter
bounds for the original data. -/
private theorem db_dc2_bottom_seed {n : ℕ} (_hn : 1 ≤ n) (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (_hDb : Bornology.IsBounded D)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (a b : ℝ) (hab : a < b)
    (hKU : closure D ×ˢ Icc a b ⊆ U)
    (u : PParabolic.Space n × ℝ → EReal) (hu : PParabolic.IsSuperparabolic p U u)
    (h : PParabolic.Space n × ℝ → ℝ) (_hh : ContinuousOn h (closure D ×ˢ Icc a b))
    (hbd : ∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b),
      (h z : EReal) ≤ u z)
    (x0 : PParabolic.Space n) (hx : x0 ∈ D) (δ m : ℝ) (hδ : 0 < δ)
    (hm : ∀ z ∈ closure D ×ˢ Icc a b, (m : EReal) < u z) :
    let c := h (x0,a)-δ/2
    ∃ r η A L : ℝ, 0 < r ∧ 0 < η ∧ 0 ≤ A ∧ 0 ≤ L ∧ a+η ≤ b ∧
      closure {x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < r} ⊆ D ∧
      (∀ z ∈ (closure {x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < r} ×ˢ Icc a (a+η)),
        (c : EReal) < u z) ∧
      c-δ/8-m ≤ A*r^(p.val/(p.val-1)) ∧
      (n:ℝ)*(A*(p.val/(p.val-1)))^(p.val-1) ≤ L ∧ c-δ/8-m ≤ L*η ∧
      let q := p.val/(p.val-1)
      1 < q ∧
      let v := fun z => c-δ/8-PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 a A L z
      v = (fun z => c-δ/8-A*PParabolic.spatialLength (z.1-x0)^q-L*(z.2-a)) ∧
      Continuous v ∧
      (∀ z, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative v z = -L) ∧
      (∀ φ : PParabolic.Space n × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
        HasCompactSupport φ →
        (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
          (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 a 1 0)
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
            (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 a 1 0)) φ z) =
          (-(n:ℝ)*q^(p.val-1))*∫ z, φ z) ∧
      PParabolic.IsWeakSubsolution p univ v ∧
      PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b) v ∧
      (∀ z ∈ closure D ×ˢ Icc a b, (v z : EReal) ≤ u z) ∧
      (∀ z ∈ Set.diff (closure D ×ˢ Icc a b)
          (closure {x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < r} ×ˢ Icc a (a+η)),
        v z ≤ m) ∧ h (x0,a)-δ < v (x0,a) := by
  classical
  dsimp only
  let c : ℝ := h (x0,a)-δ/2
  have hzC : (x0,a) ∈ closure D ×ˢ Icc a b :=
    ⟨subset_closure hx,le_rfl,hab.le⟩
  have hc : (c : EReal) < u (x0,a) :=
    (EReal.coe_lt_coe_iff.mpr (sub_lt_self _ (half_pos hδ))).trans_le
      (hbd (x0,a) (Or.inl ⟨subset_closure hx,rfl⟩))
  obtain ⟨r,η,hr,hη,hηb,hrD,hnear⟩ :=
    PParabolic.Supersolutions.Internal.Comparison.exists_bottom_strict_neighborhood D hD U hU u hu.1
      x0 hx a b c hab (hKU hzC) hc
  obtain ⟨A,L,hA,hL,hAr,hflux,hLη⟩ :=
    PParabolic.Equation.Internal.Comparison.exists_bottom_power_parameters n p r η (c-δ/8-m) hr hη
  let q : ℝ := p.val/(p.val-1)
  have hq : 1 < q := PParabolic.Equation.Internal.Comparison.bottom_power_exponent_one_lt p
  let v : PParabolic.Space n × ℝ → ℝ := fun z =>
    c-δ/8-PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 a A L z
  have hformula : v = fun z => c-δ/8-A*PParabolic.spatialLength (z.1-x0)^q-L*(z.2-a) := by
    funext z
    change c-δ/8-(A*PParabolic.spatialLength (z.1-x0)^q+L*(z.2-a)) = _
    ring
  have hradial : ContDiff ℝ 1
      (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 a 1 0) :=
    PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_contDiff p x0 a 1 0
  have hradialTime (z : PParabolic.Space n × ℝ) :
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
        (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 a 1 0) z = 0 := by
    simpa using PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_timeDerivative p x0 a 1 0 z
  have hradialFlux (z : PParabolic.Space n × ℝ) :
      PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
        (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 a 1 0) z) =
        q^(p.val-1) • PParabolic.HilbertVec.ofVec (z.1-x0) := by
    simpa only [q, one_mul, zero_mul, add_zero] using
      PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_flux p x0 a 1 0 (by norm_num) z
  have hdistributional : ∀ φ : PParabolic.Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
        (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 a 1 0)
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
          (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 a 1 0)) φ z) =
        (-(n:ℝ)*q^(p.val-1))*∫ z, φ z := by
    intro φ hφ hcpt
    have hi := PParabolic.Equation.Internal.Comparison.integral_weakIntegrand_affine_flux p
      (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 a 1 0)
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
        (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 a 1 0)) hradial x0 0
      (q^(p.val-1)) hradialTime hradialFlux φ hφ hcpt
    rw [hi]
    ring
  have hweakUniv := PParabolic.Equation.Internal.Comparison.constant_sub_bottomPowerBarrier_subsolution
    p x0 a A L (c-δ/8) hA hflux
  have hweak : PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b) v := by
    simpa only [v] using PParabolic.IsWeakSubsolution.Internal.mono_source
      hweakUniv (subset_univ _)
  have hout : ∀ z ∈ Set.diff (closure D ×ˢ Icc a b)
      (closure {x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < r} ×ˢ Icc a (a+η)), v z ≤ m := by
    intro z hz
    have hlen0 : 0 ≤ PParabolic.spatialLength (z.1-x0) := by
      rw [PParabolic.Analysis.spatialLength_eq_norm]
      exact norm_nonneg _
    have hA0 : 0 ≤ A*PParabolic.spatialLength (z.1-x0)^q :=
      mul_nonneg hA (Real.rpow_nonneg hlen0 _)
    have hL0 : 0 ≤ L*(z.2-a) := mul_nonneg hL (sub_nonneg.mpr hz.1.2.1)
    change c-δ/8-(A*PParabolic.spatialLength (z.1-x0)^q+L*(z.2-a)) ≤ m
    by_cases hxball : z.1 ∈ closure {x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < r}
    · have ht : ¬z.2 ∈ Icc a (a+η) := fun ht => hz.2 ⟨hxball,ht⟩
      have hηt : η ≤ z.2-a := by
        have hh : ¬z.2 ≤ a+η := fun h => ht ⟨hz.1.2.1,h⟩
        linarith only [lt_of_not_ge hh]
      have hprod := mul_le_mul_of_nonneg_left hηt hL
      linarith only [hLη,hprod,hA0]
    · have hxr : r ≤ PParabolic.spatialLength (z.1-x0) :=
        le_of_not_gt (fun hh => hxball (subset_closure hh))
      have hpow := Real.rpow_le_rpow hr.le hxr
        (le_trans zero_le_one hq.le)
      have hprod := mul_le_mul_of_nonneg_left hpow hA
      linarith only [hAr,hprod,hL0]
  have hord : ∀ z ∈ closure D ×ˢ Icc a b, (v z : EReal) ≤ u z := by
    intro z hz
    by_cases hzin : z ∈ closure {x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < r} ×ˢ Icc a (a+η)
    · have hv : v z ≤ c := by
        have hnonneg := PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_nonneg p x0 a A L hA hL z hz.2.1
        dsimp only [v]
        linarith only [hnonneg,hδ]
      exact (EReal.coe_le_coe_iff.mpr hv).trans (hnear z hzin).le
    · exact (EReal.coe_le_coe_iff.mpr (hout z ⟨hz,hzin⟩)).trans (hm z hz).le
  have hzero : PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 a A L (x0,a) = 0 := by
    change A*PParabolic.spatialLength (x0-x0)^q + L*(a-a) = 0
    rw [sub_self, PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVec, WithLp.toLp_zero,
      norm_zero, Real.zero_rpow (ne_of_gt (lt_trans zero_lt_one hq))]
    simp
  have hpoint : h (x0,a)-δ < v (x0,a) := by
    change h (x0,a)-δ < c-δ/8-PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 a A L (x0,a)
    rw [hzero]
    dsimp only [c]
    linarith only [hδ]
  have hbarC1 := PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_contDiff p x0 a A L
  have hvC1 : ContDiff ℝ 1 v := contDiff_const.sub hbarC1
  have hvTime (z : PParabolic.Space n × ℝ) :
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative v z = -L := by
    have hd (z : PParabolic.Space n × ℝ) : fderiv ℝ v z =
        -fderiv ℝ (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 a A L) z :=
      ((hbarC1.differentiable (by norm_num) z).hasFDerivAt.const_sub
        (c-δ/8)).fderiv
    unfold PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
    rw [hd]
    change -(PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
      (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 a A L) z) = -L
    rw [PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_timeDerivative]
  refine ⟨r,η,A,L,hr,hη,hA,hL,hηb,hrD,hnear,hAr,hflux,hLη,hq,?_,
    (continuous_const.sub (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_contDiff p x0 a A L).continuous),
    ?_,hdistributional,hweakUniv,hweak,hord,hout,hpoint⟩
  · exact hformula
  · intro z
    exact hvTime z

private theorem exists_full_range_lateral_cap {n N : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) (lo hi : Fin N → PParabolic.Space n)
    (hbox : ∀ j i, lo j i < hi j i)
    (hfaces : ∀ i, Function.Injective (fun q : Fin N × Bool =>
      if q.2 then hi q.1 i else lo q.1 i))
    (x0 : PParabolic.Space n) (hx0 : x0 ∈ frontier
      (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)))
    (r : ℝ) (hr : 0 < r) :
    let D : Set (PParabolic.Space n) := ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)
    ∃ hD : IsOpen D, ∃ hDb : Bornology.IsBounded D,
      ∃ hLip : PParabolic.Analysis.HasLipschitzBoundary D, ∃ B : PParabolic.FunctionSpaces.W1pFunction D p.q,
      ∃ cap : PParabolic.Space n → ℝ,
      PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D hD hDb hLip B ∧
      cap =ᵐ[volume.restrict D] B.toFun ∧
      ContinuousOn cap (closure D) ∧ cap x0 = 0 ∧
      (∀ x ∈ closure D, 0 ≤ cap x) ∧
      (∀ a₀ d : ℝ, a₀ < d →
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a₀ d
          (fun z => B.toFun z.1)
          (fun z => PParabolic.HilbertVec.ofVec (B.grad z.1))) ∧
      (∀ x ∈ closure D \ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r, 0 < cap x) ∧
      (∀ a₀ d c t₀ A L : ℝ, a₀ < d → 0 ≤ A → 0 ≤ L →
        L ≤ A^(p.val-1) →
        PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a₀ d)
          (fun z => c-A*cap z.1-L*|z.2-t₀|)) := by
  classical
  dsimp only
  let D : Set (PParabolic.Space n) := ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)
  by_cases hn2 : 2 ≤ n
  · have hcap := PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.db_dc23_poisson_cap hn2 p lo hi hbox hfaces x0 hx0 r hr
    dsimp only at hcap
    rcases hcap with ⟨_hopen, _hbounded, _hLip, _hExteriorDensity,
      _g, _hg, _hg01, _hgnear, _hgone, B, cap, htrace, hPDE, hAE, hcont,
      _hboundary, hzero, _hgzero,
      hnonneg, _hpos, _hfront, hpositive, _hmin, henergy, _hflux, _htime,
      _hdistributional, hweak⟩
    refine ⟨_hopen, _hbounded, _hLip, B, cap, hPDE, hAE, hcont,
      hzero, hnonneg, henergy, hpositive, ?_⟩
    intro a₀ d c t₀ A L ha hA hL hAL
    exact hweak a₀ d c t₀ A L ha hA hL hAL
  · have hn1 : n = 1 := by omega
    subst n
    have hcap := PParabolic.Dirichlet.Internal.Comparison.distinct_interval_union_cap_source p lo hi hbox hfaces
      x0 hx0 r hr
    dsimp only at hcap
    rcases hcap with ⟨cap, hcont, hzero, hpositive, _hmin, htail⟩
    rcases htail with ⟨hopen, hbounded, hLip,
      B, hBcap, hPDE, hmore⟩
    have hAE : cap =ᵐ[volume.restrict D] B.toFun := by
      filter_upwards [] with x
      exact congrFun hBcap.symm x
    have hnonneg : ∀ x ∈ closure D, 0 ≤ cap x := by
      intro x hx
      by_cases hxeq : x = x0
      · rw [hxeq, hzero]
      · exact (hpositive x hx hxeq).le
    have hpositiveOutside : ∀ x ∈ closure D \ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r,
        0 < cap x := by
      intro x hx
      apply hpositive x hx.1
      intro hxeq
      subst x
      have hball : x0 ∈ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r := by
        change PParabolic.spatialLength (x0-x0) < r
        simpa [PParabolic.Analysis.spatialLength_eq_norm] using hr
      exact hx.2 hball
    rcases hmore with ⟨M, C, l, rr, cComp, _hunion, _hinterval,
      _hformula, _hgradient, _hboundedImage, henergyCap, hfamily⟩
    have henergy : ∀ a₀ d : ℝ, a₀ < d →
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a₀ d
          (fun z => B.toFun z.1)
          (fun z => PParabolic.HilbertVec.ofVec (B.grad z.1)) := by
      intro a₀ d had
      simpa only [hBcap] using henergyCap a₀ d had
    refine ⟨hopen, hbounded, hLip, B, cap, hPDE, hAE, hcont, hzero,
      hnonneg, henergy, hpositiveOutside, ?_⟩
    intro a₀ d c t₀ A L ha hA hL hAL
    rcases hfamily a₀ d ha A L c t₀ hA hL hAL with
      ⟨_henergy, _hcont, _htime, _hsign, _hspace, _htest, _hflux, hweak⟩
    exact hweak

end Wiener.Resolutivity.Dirichlet

namespace Wiener.Resolutivity.Dirichlet

/-- The actual lateral local seed from the all-exponent cap and the original
superparabolic function. -/
private theorem db_dc2_lateral_seed {n N : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (lo hi : Fin N → PParabolic.Space n) (hbox : ∀ j i, lo j i < hi j i)
    (hfaces : ∀ i, Function.Injective (fun q : Fin N × Bool =>
      if q.2 then hi q.1 i else lo q.1 i))
    (a b : ℝ) (hab : a < b)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (hKU : closure ( (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j))) ×ˢ Icc a b ⊆ U)
    (u : PParabolic.Space n × ℝ → EReal) (hu : PParabolic.IsSuperparabolic p U u)
    (h : PParabolic.Space n × ℝ → ℝ)
    (_hh : ContinuousOn h
      (closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b))
    (hbd : ∀ z ∈
      (closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ {a}) ∪
        (frontier (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b),
      (h z : EReal) ≤ u z)
    (δ : ℝ) (hδ : 0 < δ) (m : ℝ)
    (hm : ∀ z ∈ closure ( (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j))) ×ˢ Icc a b,
      (m : EReal) < u z)
    (x0 : PParabolic.Space n) (hx0 : x0 ∈ frontier
      (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)))
    (t0 : ℝ) (ht0 : t0 ∈ Icc a b) :
    let D : Set (PParabolic.Space n) := ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)
    let K : Set (PParabolic.Space n × ℝ) := closure D ×ˢ Icc a b
    ∃ r η : ℝ, 0 < r ∧ 0 < η ∧
      (∃ y ∈ D, y ≠ x0 ∧ r < PParabolic.spatialLength (y-x0)) ∧
      (∀ z ∈ K, PParabolic.spatialLength (z.1-x0) ≤ r →
        z.2 ∈ Icc (t0-η) (t0+η) →
        (h (x0,t0)-δ/2 : EReal) < u z) ∧
      ∃ (hD : IsOpen D) (hDb : Bornology.IsBounded D)
        (hLip : PParabolic.Analysis.HasLipschitzBoundary D) (B : PParabolic.FunctionSpaces.W1pFunction D p.q)
        (cap : PParabolic.Space n → ℝ) (β L A : ℝ) (seed : PParabolic.Space n × ℝ → ℝ),
        PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D hD hDb hLip B ∧
        cap =ᵐ[volume.restrict D] B.toFun ∧
        ContinuousOn cap (closure D) ∧ cap x0 = 0 ∧
        (∀ x ∈ closure D, 0 ≤ cap x) ∧
        (∀ x ∈ closure D \ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r, 0 < cap x) ∧
        (∃ xMin ∈ closure D \ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r,
          β = cap xMin ∧ 0 < β ∧
          ∀ x ∈ closure D \ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r, β ≤ cap x) ∧
        0 ≤ L ∧ h (x0,t0)-δ/2-δ/8-m ≤ L*η ∧
        0 ≤ A ∧ L ≤ A^(p.val-1) ∧ h (x0,t0)-δ/2-δ/8-m ≤ A*β ∧
        (seed = fun z : PParabolic.Space n × ℝ =>
          h (x0,t0)-δ/2-δ/8-A*cap z.1-L*|z.2-t0|) ∧
        ContinuousOn seed K ∧
        (∀ a₀ d : ℝ, a₀ < d →
          PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a₀ d
            (fun z => B.toFun z.1)
            (fun z => PParabolic.HilbertVec.ofVec (B.grad z.1))) ∧
        PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b) seed ∧
        (∀ z ∈ K, (seed z : EReal) ≤ u z) ∧
        (∀ z ∈ K, PParabolic.spatialLength (z.1-x0) ≤ r →
          z.2 ∈ Icc (t0-η) (t0+η) → seed z < h (x0,t0)-δ/2) ∧
        (∀ z ∈ K,
          ¬ (PParabolic.spatialLength (z.1-x0) ≤ r ∧
            z.2 ∈ Icc (t0-η) (t0+η)) → seed z ≤ m) ∧
        (∀ ext : PParabolic.Space n → ℝ, EqOn ext cap (closure D) →
          PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b)
            (fun z => h (x0,t0)-δ/2-δ/8-A*ext z.1-L*|z.2-t0|)) ∧
        h (x0,t0)-δ < seed (x0,t0) ∧
        seed (x0,t0) = h (x0,t0)-5*δ/8 := by
  classical
  dsimp only
  let D : Set (PParabolic.Space n) := ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)
  let K : Set (PParabolic.Space n × ℝ) := closure D ×ˢ Icc a b
  have hDopen : IsOpen D := isOpen_iUnion (fun j =>
    PParabolic.Equation.Internal.Comparison.spatialBox_isOpen (lo j) (hi j))
  have hx0notD : x0 ∉ D := by
    have hfront := hx0
    rw [hDopen.frontier_eq] at hfront
    exact hfront.2
  have hzU : (x0,t0) ∈ U := hKU ⟨frontier_subset_closure hx0, ht0.1, ht0.2⟩
  have hc : ((h (x0,t0)-δ/2 : ℝ) : EReal) < u (x0,t0) := by
    have hlt : h (x0,t0)-δ/2 < h (x0,t0) := by linarith
    exact (EReal.coe_lt_coe_iff.mpr hlt).trans_le
      (hbd (x0,t0) (Or.inr ⟨hx0, ht0⟩))
  have hev : ∀ᶠ z in 𝓝 (x0,t0),
      ((h (x0,t0)-δ/2 : ℝ) : EReal) < u z := by
    simpa only [hU.nhdsWithin_eq hzU] using hu.1 (x0,t0) hzU _ hc
  obtain ⟨ρ, hρ, hρball⟩ := PParabolic.Analysis.Internal.Comparison.spaceTimeBall_small (x0,t0)
    (Filter.inter_mem hev (hU.mem_nhds hzU))
  obtain ⟨y, hyD, _hyBall⟩ := Metric.mem_closure_iff.mp
    (frontier_subset_closure hx0) 1 (by norm_num)
  have hyx0 : y ≠ x0 := by
    intro hEq
    subst y
    exact hx0notD hyD
  have hdist : 0 < PParabolic.spatialLength (y-x0) := by
    have hvec : PParabolic.HilbertVec.ofVecL n (y-x0) ≠ 0 := by
      intro hzero
      have hdiff : y-x0 = 0 := by
        have hcoord := congrArg (PParabolic.HilbertVec.toVec (n := n)) hzero
        apply funext
        intro i
        have hi := congrFun hcoord i
        simpa only [PParabolic.HilbertVec.toVec, PParabolic.HilbertVec.ofVecL_apply,
          PParabolic.HilbertVec.toVec_ofVec, Pi.zero_apply, PiLp.zero_apply] using hi
      exact hyx0 (sub_eq_zero.mp hdiff)
    rw [PParabolic.Analysis.spatialLength_eq_norm]
    exact norm_pos_iff.mpr hvec
  let r : ℝ := min (ρ/4) (PParabolic.spatialLength (y-x0)/2)
  let η : ℝ := ρ/4
  have hr : 0 < r := lt_min (by positivity) (half_pos hdist)
  have hrρ : r ≤ ρ/4 := min_le_left _ _
  have hrdist : r < PParabolic.spatialLength (y-x0) := by
    calc
      r ≤ PParabolic.spatialLength (y-x0)/2 := min_le_right _ _
      _ < PParabolic.spatialLength (y-x0) := half_lt_self hdist
  have hη : 0 < η := by dsimp [η]; positivity
  have hlocal : ∀ z : PParabolic.Space n × ℝ, PParabolic.spatialLength (z.1-x0) ≤ r →
      z.2 ∈ Icc (t0-η) (t0+η) →
      ((h (x0,t0)-δ/2 : ℝ) : EReal) < u z := by
    intro z hx ht
    have ht' : z.2 ∈ Icc (t0-ρ/4) (t0+ρ/4) := by
      simpa only [η] using ht
    have htabs : |z.2-t0| ≤ ρ/4 := by
      rw [abs_le]
      constructor <;> linarith [ht'.1, ht'.2]
    have hnonneg : 0 ≤ PParabolic.spatialLength (z.1-x0) := by
      rw [PParabolic.Analysis.spatialLength_eq_norm]
      exact norm_nonneg _
    have hxsq : PParabolic.spatialLength (z.1-x0)^2 ≤ (ρ/4)^2 :=
      pow_le_pow_left₀ hnonneg (hx.trans hrρ) 2
    have htsq : (z.2-t0)^2 ≤ (ρ/4)^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) htabs 2
    have hball : z ∈ PParabolic.Analysis.Internal.Comparison.spaceTimeBall (x0,t0) ρ := by
      change Real.sqrt (PParabolic.spatialLength (z.1-x0)^2+(z.2-t0)^2) < ρ
      apply (Real.sqrt_lt' hρ).mpr
      nlinarith only [hxsq, htsq, sq_pos_of_pos hρ]
    exact (hρball hball).1
  obtain ⟨hD, hDb, hLip, B, cap, hPDE, hcapAE, hcapCont, hcapZero,
      hcapNonneg, hcapEnergy, hcapPositive, hcapWeak⟩ :=
    exists_full_range_lateral_cap hn p lo hi hbox hfaces x0 hx0 r hr
  have hfar : (closure D \ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r).Nonempty :=
    ⟨y, subset_closure hyD, not_lt_of_ge hrdist.le⟩
  have hfarCompact : IsCompact (closure D \ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r) := by
    exact hDb.isCompact_closure.of_isClosed_subset
      (isClosed_closure.sdiff (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 r)) sdiff_subset
  have hfarCont : ContinuousOn cap (closure D \ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r) :=
    hcapCont.mono (fun _ hx => hx.1)
  obtain ⟨xMin, hxMin, hMin⟩ := hfarCompact.exists_isMinOn hfar hfarCont
  let β : ℝ := cap xMin
  have hβ : 0 < β := hcapPositive xMin hxMin
  have hβmin : ∀ x ∈ closure D \ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r, β ≤ cap x := by
    intro x hx
    exact hMin hx
  let M : ℝ := h (x0,t0)-δ/2-δ/8-m
  obtain ⟨L, hL, hLη, A, hA, hLA, hAβ⟩ :=
    PParabolic.Dirichlet.Internal.Comparison.exists_lateral_cap_parameters p β η M hβ hη
  let seed : PParabolic.Space n × ℝ → ℝ := fun z =>
    h (x0,t0)-δ/2-δ/8-A*cap z.1-L*|z.2-t0|
  have hseedCont : ContinuousOn seed K := by
    have hcapTime : ContinuousOn (fun z : PParabolic.Space n × ℝ => cap z.1) K :=
      hcapCont.comp continuous_fst.continuousOn (fun z hz => hz.1)
    have htime : Continuous (fun z : PParabolic.Space n × ℝ => |z.2-t0|) :=
      continuous_abs.comp (continuous_snd.sub continuous_const)
    exact (continuousOn_const.sub (continuousOn_const.mul hcapTime)).sub
      (continuousOn_const.mul htime.continuousOn)
  have hseedEnergy : ∀ a₀ d : ℝ, a₀ < d →
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a₀ d
        (fun z => B.toFun z.1)
        (fun z => PParabolic.HilbertVec.ofVec (B.grad z.1)) := by
    intro a₀ d had
    exact hcapEnergy a₀ d had
  have hseedWeak : PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b) seed := by
    simpa only [seed] using hcapWeak a b (h (x0,t0)-δ/2-δ/8) t0 A L
      hab hA hL hLA
  have hseedle : ∀ z ∈ K, (seed z : EReal) ≤ u z := by
    intro z hz
    by_cases hnear : PParabolic.spatialLength (z.1-x0) ≤ r ∧ z.2 ∈ Icc (t0-η) (t0+η)
    · have hterm : 0 ≤ A*cap z.1 + L*|z.2-t0| := by
        apply add_nonneg
        · exact mul_nonneg hA (hcapNonneg z.1 hz.1)
        · exact mul_nonneg hL (abs_nonneg _)
      have hle : seed z ≤ h (x0,t0)-δ/2 := by
        dsimp [seed]
        linarith [hterm, hδ]
      exact ((EReal.coe_le_coe_iff.mpr hle).trans_lt
        (hlocal z hnear.1 hnear.2)).le
    · have hfarBound : seed z ≤ m := by
        by_cases hspace : PParabolic.spatialLength (z.1-x0) ≤ r
        · have htimeNot : z.2 ∉ Icc (t0-η) (t0+η) := fun ht => hnear ⟨hspace,ht⟩
          have htimeLarge : η ≤ |z.2-t0| := by
            change ¬ (t0-η ≤ z.2 ∧ z.2 ≤ t0+η) at htimeNot
            rcases not_and_or.mp htimeNot with hleft | hright
            · have hlt : z.2 < t0-η := lt_of_not_ge hleft
              rw [abs_of_neg (by linarith : z.2-t0 < 0)]
              linarith
            · have hgt : t0+η < z.2 := lt_of_not_ge hright
              rw [abs_of_pos (by linarith : 0 < z.2-t0)]
              linarith
          have htimeM : M ≤ L*|z.2-t0| := by
            exact hLη.trans (mul_le_mul_of_nonneg_left htimeLarge hL)
          have hspaceNonneg : 0 ≤ A*cap z.1 :=
            mul_nonneg hA (hcapNonneg z.1 hz.1)
          dsimp only [M] at htimeM
          dsimp [seed, M]
          nlinarith only [htimeM, hspaceNonneg]
        · have hxoutside : z.1 ∈ closure D \ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r :=
            ⟨hz.1, not_lt_of_ge (le_of_not_ge hspace)⟩
          have hcapLarge : β ≤ cap z.1 := hβmin z.1 hxoutside
          have hspaceM : M ≤ A*cap z.1 :=
            hAβ.trans (mul_le_mul_of_nonneg_left hcapLarge hA)
          have htimeNonneg : 0 ≤ L*|z.2-t0| :=
            mul_nonneg hL (abs_nonneg _)
          dsimp only [M] at hspaceM
          dsimp [seed, M]
          nlinarith only [hspaceM, htimeNonneg]
      have hmz : (m : EReal) < u z := by
        apply hm z
        simpa only [K, D] using hz
      exact (EReal.coe_le_coe_iff.mpr hfarBound).trans hmz.le
  have hseedNear : ∀ z ∈ K, PParabolic.spatialLength (z.1-x0) ≤ r →
      z.2 ∈ Icc (t0-η) (t0+η) → seed z < h (x0,t0)-δ/2 := by
    intro z hz hx ht
    have hterm : 0 ≤ A*cap z.1 + L*|z.2-t0| := by
      apply add_nonneg
      · exact mul_nonneg hA (hcapNonneg z.1 hz.1)
      · exact mul_nonneg hL (abs_nonneg _)
    dsimp [seed]
    linarith [hterm,hδ]
  have hseedFar : ∀ z ∈ K,
      ¬ (PParabolic.spatialLength (z.1-x0) ≤ r ∧ z.2 ∈ Icc (t0-η) (t0+η)) → seed z ≤ m := by
    intro z hz hnot
    by_cases hspace : PParabolic.spatialLength (z.1-x0) ≤ r
    · have htimeNot : z.2 ∉ Icc (t0-η) (t0+η) := fun ht => hnot ⟨hspace,ht⟩
      have htimeLarge : η ≤ |z.2-t0| := by
        change ¬ (t0-η ≤ z.2 ∧ z.2 ≤ t0+η) at htimeNot
        rcases not_and_or.mp htimeNot with hleft | hright
        · have hlt : z.2 < t0-η := lt_of_not_ge hleft
          rw [abs_of_neg (by linarith : z.2-t0 < 0)]
          linarith
        · have hgt : t0+η < z.2 := lt_of_not_ge hright
          rw [abs_of_pos (by linarith : 0 < z.2-t0)]
          linarith
      have htimeM : M ≤ L*|z.2-t0| :=
        hLη.trans (mul_le_mul_of_nonneg_left htimeLarge hL)
      have hspaceNonneg : 0 ≤ A*cap z.1 :=
        mul_nonneg hA (hcapNonneg z.1 hz.1)
      dsimp only [M] at htimeM
      dsimp [seed,M]
      nlinarith only [htimeM,hspaceNonneg]
    · have hxoutside : z.1 ∈ closure D \ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r :=
        ⟨hz.1, not_lt_of_ge (le_of_not_ge hspace)⟩
      have hcapLarge : β ≤ cap z.1 := hβmin z.1 hxoutside
      have hspaceM : M ≤ A*cap z.1 :=
        hAβ.trans (mul_le_mul_of_nonneg_left hcapLarge hA)
      have htimeNonneg : 0 ≤ L*|z.2-t0| :=
        mul_nonneg hL (abs_nonneg _)
      dsimp only [M] at hspaceM
      dsimp [seed,M]
      nlinarith only [hspaceM,htimeNonneg]
  have hseedPoint : seed (x0,t0) = h (x0,t0)-5*δ/8 := by
    simp [seed, hcapZero]
    ring
  have hseedGain : h (x0,t0)-δ < seed (x0,t0) := by
    rw [hseedPoint]
    linarith
  have hseedWeakExt : ∀ ext : PParabolic.Space n → ℝ, EqOn ext cap (closure D) →
      PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b)
        (fun z => h (x0,t0)-δ/2-δ/8-A*ext z.1-L*|z.2-t0|) := by
    intro ext hext
    apply PParabolic.IsWeakSubsolution.Internal.congr_source
      (hDopen.prod isOpen_Ioo) hseedWeak
    intro z hz
    dsimp [seed]
    rw [hext (subset_closure hz.1)]
  have hlocalK : ∀ z ∈ K, PParabolic.spatialLength (z.1-x0) ≤ r →
      z.2 ∈ Icc (t0-η) (t0+η) →
      ((h (x0,t0)-δ/2 : ℝ) : EReal) < u z := by
    intro z _ hx ht
    exact hlocal z hx ht
  refine ⟨r,η,hr,hη,⟨y,hyD,hyx0,hrdist⟩,hlocalK,?_⟩
  refine ⟨hD,hDb,hLip,B,cap,β,L,A,seed,?_⟩
  dsimp only [M] at hLη hAβ
  exact ⟨hPDE,hcapAE,hcapCont,hcapZero,hcapNonneg,hcapPositive,
    ⟨xMin,hxMin,rfl,hβ,hβmin⟩,hL,hLη,hA,hLA,hAβ,rfl,
    hseedCont,hseedEnergy,hseedWeak,hseedle,hseedNear,hseedFar,
    hseedWeakExt,hseedGain,hseedPoint⟩

private theorem exists_dc2_boundary_seed {n N : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (lo hi : Fin N → PParabolic.Space n) (hbox : ∀ j i, lo j i < hi j i)
    (hfaces : ∀ i, Function.Injective (fun q : Fin N × Bool =>
      if q.2 then hi q.1 i else lo q.1 i))
    (hDb : Bornology.IsBounded (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)))
    (a b : ℝ) (hab : a < b)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (hKU : closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b ⊆ U)
    (u : PParabolic.Space n × ℝ → EReal) (hu : PParabolic.IsSuperparabolic p U u)
    (h : PParabolic.Space n × ℝ → ℝ)
    (hh : ContinuousOn h
      (closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b))
    (hbd : ∀ z ∈ (closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ {a}) ∪
      (frontier (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b),
      (h z : EReal) ≤ u z)
    (δ m : ℝ) (hδ : 0 < δ)
    (hm : ∀ z ∈ closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b,
      (m : EReal) < u z)
    (z : PParabolic.Space n × ℝ)
    (hz : z ∈ (closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ {a}) ∪
      (frontier (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b)) :
    ∃ v : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn v (closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b) ∧
      PParabolic.IsWeakSubsolution p
        ((⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Ioo a b) v ∧
      (∀ w ∈ closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b,
        (v w : EReal) ≤ u w) ∧ h z-δ < v z ∧
((z.1 ∈ (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ∧ z.2 = a ∧
        ∃ (r η A L : ℝ),
          0 < r ∧ 0 < η ∧ 0 ≤ A ∧ 0 ≤ L ∧ a+η ≤ b ∧
          closure {x : PParabolic.Space n | PParabolic.spatialLength (x-z.1) < r} ⊆ (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ∧
          (∀ w ∈ closure {x : PParabolic.Space n | PParabolic.spatialLength (x-z.1) < r} ×ˢ Icc a (a+η),
            ((h (z.1,a)-δ/2 : ℝ) : EReal) < u w) ∧
          h (z.1,a)-δ/2-δ/8-m ≤ A*r^(p.val/(p.val-1)) ∧
          (n:ℝ)*(A*(p.val/(p.val-1)))^(p.val-1) ≤ L ∧
          h (z.1,a)-δ/2-δ/8-m ≤ L*η ∧
          1 < p.val/(p.val-1) ∧
          v = (fun w => h (z.1,a)-δ/2-δ/8-
            PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p z.1 a A L w)) ∨
      (z.1 ∈ frontier (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ∧ z.2 ∈ Icc a b ∧
        ∃ (r η : ℝ), 0 < r ∧ 0 < η ∧
          (∃ y ∈ (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)), y ≠ z.1 ∧ r < PParabolic.spatialLength (y-z.1)) ∧
          (∀ w ∈ closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b,
            PParabolic.spatialLength (w.1-z.1) ≤ r →
            w.2 ∈ Icc (z.2-η) (z.2+η) →
            ((h (z.1,z.2)-δ/2 : ℝ) : EReal) < u w) ∧
          ∃ (hD : IsOpen (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j))) (hDb : Bornology.IsBounded (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)))
            (hLip : PParabolic.Analysis.HasLipschitzBoundary (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j))) (B : PParabolic.FunctionSpaces.W1pFunction (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) p.q)
            (cap : PParabolic.Space n → ℝ) (β L A : ℝ),
            PParabolic.Elliptic.Internal.Comparison.PoissonEquation p (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) hD hDb hLip B ∧
            cap =ᵐ[volume.restrict (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j))] B.toFun ∧
            ContinuousOn cap (closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j))) ∧ cap z.1 = 0 ∧
            (∀ y ∈ closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)), 0 ≤ cap y) ∧
            (∀ y ∈ closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) \ PParabolic.Elliptic.Internal.Comparison.centeredBall z.1 r, 0 < cap y) ∧
            (∃ xMin ∈ closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) \ PParabolic.Elliptic.Internal.Comparison.centeredBall z.1 r,
              β = cap xMin ∧ 0 < β ∧
              ∀ y ∈ closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) \ PParabolic.Elliptic.Internal.Comparison.centeredBall z.1 r, β ≤ cap y) ∧
            0 ≤ L ∧ h (z.1,z.2)-δ/2-δ/8-m ≤ L*η ∧ 0 ≤ A ∧
            L ≤ A^(p.val-1) ∧ h (z.1,z.2)-δ/2-δ/8-m ≤ A*β ∧
            v = (fun w => h (z.1,z.2)-δ/2-δ/8-
              A*cap w.1-L*|w.2-z.2|) ∧
            (∀ w ∈ closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b,
              PParabolic.spatialLength (w.1-z.1) ≤ r →
              w.2 ∈ Icc (z.2-η) (z.2+η) →
              v w < h (z.1,z.2)-δ/2) ∧
            (∀ w ∈ closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b,
              ¬ (PParabolic.spatialLength (w.1-z.1) ≤ r ∧
                w.2 ∈ Icc (z.2-η) (z.2+η)) → v w ≤ m) ∧
            (∀ ext : PParabolic.Space n → ℝ, EqOn ext cap (closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j))) →
              PParabolic.IsWeakSubsolution p ((⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Ioo a b)
                (fun w => h (z.1,z.2)-δ/2-δ/8-
                  A*ext w.1-L*|w.2-z.2|)) ∧
            h (z.1,z.2)-δ < v (z.1,z.2) ∧
            v (z.1,z.2) = h (z.1,z.2)-5*δ/8)) := by
  classical
  let D : Set (PParabolic.Space n) := ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)
  let C : Set (PParabolic.Space n × ℝ) := closure D ×ˢ Icc a b
  have hDopen : IsOpen D := isOpen_iUnion (fun j =>
    PParabolic.Equation.Internal.Comparison.spatialBox_isOpen (lo j) (hi j))
  rcases Set.mem_or_mem_of_mem_union hz with hbot | hlat
  · rcases Set.mem_prod.mp hbot with ⟨hxcl, hta⟩
    have htime : z.2 = a := by simpa using hta
    by_cases hxfront : z.1 ∈ frontier D
    · obtain ⟨r,η,hr,hη,hy,hlocal,hD',hDb',hLip,B,cap,β,L,A,seed,
        hPDE,hAE,hcapCont,hzero,hcapNonneg,hcapPos,hmin,hL,hLη,hA,hLA,hAβ,
        hformula,hseedCont,henergy,hweak,hseedle,hseedNear,hseedFar,hseedExt,
        hgain,hpoint⟩ := db_dc2_lateral_seed hn p lo hi hbox hfaces a b hab U hU
          (by simpa [D] using hKU) u hu h hh hbd δ hδ m hm z.1 hxfront z.2
          (by rw [htime]; exact ⟨le_rfl,hab.le⟩)
      have hztime : z.2 ∈ Icc a b := by
        rw [htime]
        exact ⟨le_rfl,hab.le⟩
      refine ⟨seed,hseedCont,?_,hseedle,?_,Or.inr ?_⟩
      · simpa only [← hformula] using hseedExt cap (fun _ _ => rfl)
      · have hpair : (z.1,z.2) = z := Prod.eta z
        rw [← hpair]
        exact hgain
      · refine ⟨hxfront,hztime,r,η,hr,hη,hy,hlocal,hD',hDb',hLip,B,cap,β,L,A,
          hPDE,hAE,hcapCont,hzero,hcapNonneg,hcapPos,hmin,hL,hLη,hA,hLA,hAβ,
          ?_,hseedNear,hseedFar,hseedExt,hgain,hpoint⟩
        simpa only [Prod.eta] using hformula
    · have hxD : z.1 ∈ D := by
        by_contra hxnot
        have hxfront' : z.1 ∈ frontier D := by
          rw [hDopen.frontier_eq]
          exact ⟨hxcl,hxnot⟩
        exact hxfront hxfront'
      obtain ⟨r,η,A,L,hr,hη,hA,hL,hηb,hrD,hnear,hAr,hflux,hLη,hq,
        hformula,hcont,htimeDeriv,hdistribution,hweakU,hweakK,horder,hout,hpoint⟩ :=
        db_dc2_bottom_seed hn p D hDopen hDb
          U hU a b hab (by simpa [D] using hKU) u hu h hh hbd z.1 hxD δ m hδ hm
      let v : PParabolic.Space n × ℝ → ℝ := fun w =>
        h (z.1,a)-δ/2-δ/8-PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p z.1 a A L w
      refine ⟨v,hcont.continuousOn,hweakK,horder,?_,Or.inl ?_⟩
      · have hpairTime : (z.1,a) = z := by
          simpa [htime] using (Prod.eta z)
        rw [← hpairTime]
        exact hpoint
      · refine ⟨hxD,htime,r,η,A,L,hr,hη,hA,hL,hηb,hrD,?_,hAr,hflux,hLη,?_,rfl⟩
        · simpa only using hnear
        · exact hq
  · have hxfront : z.1 ∈ frontier D := by simpa [D] using hlat.1
    obtain ⟨r,η,hr,hη,hy,hlocal,hD',hDb',hLip,B,cap,β,L,A,seed,
      hPDE,hAE,hcapCont,hzero,hcapNonneg,hcapPos,hmin,hL,hLη,hA,hLA,hAβ,
      hformula,hseedCont,henergy,hweak,hseedle,hseedNear,hseedFar,hseedExt,
      hgain,hpoint⟩ := db_dc2_lateral_seed hn p lo hi hbox hfaces a b hab U hU
        (by simpa [D] using hKU) u hu h hh hbd δ hδ m hm z.1 hxfront z.2 hlat.2
    refine ⟨seed,hseedCont,?_,hseedle,?_,Or.inr ?_⟩
    · simpa only [← hformula] using hseedExt cap (fun _ _ => rfl)
    · have hpair : (z.1,z.2) = z := Prod.eta z
      rw [← hpair]
      exact hgain
    · refine ⟨hxfront,hlat.2,r,η,hr,hη,hy,hlocal,hD',hDb',hLip,B,cap,β,L,A,
        hPDE,hAE,hcapCont,hzero,hcapNonneg,hcapPos,hmin,hL,hLη,hA,hLA,hAβ,
        ?_,hseedNear,hseedFar,hseedExt,hgain,hpoint⟩
      simpa only [Prod.eta] using hformula


/-- Compactness selects finitely many local boundary seeds whose maximum is continuous,
a weak subsolution, and ordered as stated. -/
private theorem db_dc2_finite_max {n N : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (lo hi : Fin N → PParabolic.Space n) (hbox : ∀ j i, lo j i < hi j i)
    (hfaces : ∀ i, Function.Injective (fun q : Fin N × Bool =>
      if q.2 then hi q.1 i else lo q.1 i))
    (a b : ℝ) (hab : a < b)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (hKU : closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b ⊆ U)
    (u : PParabolic.Space n × ℝ → EReal) (hu : PParabolic.IsSuperparabolic p U u)
    (h : PParabolic.Space n × ℝ → ℝ)
    (hh : ContinuousOn h
      (closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b))
    (hbd : ∀ z ∈ (closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ {a}) ∪
      (frontier (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b),
      (h z : EReal) ≤ u z)
    (δ : ℝ) (hδ : 0 < δ) (m : ℝ)
    (hm : ∀ z ∈ closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b,
      (m : EReal) < u z) :
    let D : Set (PParabolic.Space n) := ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)
    let C : Set (PParabolic.Space n × ℝ) := closure D ×ˢ Icc a b
    let P : Set (PParabolic.Space n × ℝ) :=
      (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)
    let I := {z : PParabolic.Space n × ℝ // z ∈ P}
    ∃ seed : I → PParabolic.Space n × ℝ → ℝ,
      (∀ i, ContinuousOn (seed i) C ∧
        PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b) (seed i) ∧
        (∀ z ∈ C, (seed i z : EReal) ≤ u z) ∧ h i.1-δ < seed i i.1) ∧
      (∀ i, ((i.1.1 ∈ D ∧ i.1.2 = a ∧
        ∃ (r η A L : ℝ),
          0 < r ∧ 0 < η ∧ 0 ≤ A ∧ 0 ≤ L ∧ a+η ≤ b ∧
          closure {x : PParabolic.Space n | PParabolic.spatialLength (x-i.1.1) < r} ⊆ D ∧
          (∀ w ∈ closure {x : PParabolic.Space n | PParabolic.spatialLength (x-i.1.1) < r} ×ˢ Icc a (a+η),
            ((h (i.1.1,a)-δ/2 : ℝ) : EReal) < u w) ∧
          h (i.1.1,a)-δ/2-δ/8-m ≤ A*r^(p.val/(p.val-1)) ∧
          (n:ℝ)*(A*(p.val/(p.val-1)))^(p.val-1) ≤ L ∧
          h (i.1.1,a)-δ/2-δ/8-m ≤ L*η ∧
          1 < p.val/(p.val-1) ∧
          seed i = (fun w => h (i.1.1,a)-δ/2-δ/8-
            PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p i.1.1 a A L w)) ∨
      (i.1.1 ∈ frontier D ∧ i.1.2 ∈ Icc a b ∧
        ∃ (r η : ℝ), 0 < r ∧ 0 < η ∧
          (∃ y ∈ D, y ≠ i.1.1 ∧ r < PParabolic.spatialLength (y-i.1.1)) ∧
          (∀ w ∈ closure D ×ˢ Icc a b,
            PParabolic.spatialLength (w.1-i.1.1) ≤ r →
            w.2 ∈ Icc (i.1.2-η) (i.1.2+η) →
            ((h (i.1.1,i.1.2)-δ/2 : ℝ) : EReal) < u w) ∧
          ∃ (hD : IsOpen D) (hDb : Bornology.IsBounded D)
            (hLip : PParabolic.Analysis.HasLipschitzBoundary D) (B : PParabolic.FunctionSpaces.W1pFunction D p.q)
            (cap : PParabolic.Space n → ℝ) (β L A : ℝ),
            PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D hD hDb hLip B ∧
            cap =ᵐ[volume.restrict D] B.toFun ∧
            ContinuousOn cap (closure D) ∧ cap i.1.1 = 0 ∧
            (∀ y ∈ closure D, 0 ≤ cap y) ∧
            (∀ y ∈ closure D \ PParabolic.Elliptic.Internal.Comparison.centeredBall i.1.1 r, 0 < cap y) ∧
            (∃ xMin ∈ closure D \ PParabolic.Elliptic.Internal.Comparison.centeredBall i.1.1 r,
              β = cap xMin ∧ 0 < β ∧
              ∀ y ∈ closure D \ PParabolic.Elliptic.Internal.Comparison.centeredBall i.1.1 r, β ≤ cap y) ∧
            0 ≤ L ∧ h (i.1.1,i.1.2)-δ/2-δ/8-m ≤ L*η ∧ 0 ≤ A ∧
            L ≤ A^(p.val-1) ∧ h (i.1.1,i.1.2)-δ/2-δ/8-m ≤ A*β ∧
            seed i = (fun w => h (i.1.1,i.1.2)-δ/2-δ/8-
              A*cap w.1-L*|w.2-i.1.2|) ∧
            (∀ w ∈ closure D ×ˢ Icc a b,
              PParabolic.spatialLength (w.1-i.1.1) ≤ r →
              w.2 ∈ Icc (i.1.2-η) (i.1.2+η) →
              seed i w < h (i.1.1,i.1.2)-δ/2) ∧
            (∀ w ∈ closure D ×ˢ Icc a b,
              ¬ (PParabolic.spatialLength (w.1-i.1.1) ≤ r ∧
                w.2 ∈ Icc (i.1.2-η) (i.1.2+η)) → seed i w ≤ m) ∧
            (∀ ext : PParabolic.Space n → ℝ, EqOn ext cap (closure D) →
              PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b)
                (fun w => h (i.1.1,i.1.2)-δ/2-δ/8-
                  A*ext w.1-L*|w.2-i.1.2|)) ∧
            h (i.1.1,i.1.2)-δ < seed i (i.1.1,i.1.2) ∧
            seed i (i.1.1,i.1.2) = h (i.1.1,i.1.2)-5*δ/8))) ∧
      ∃ ε : I → ℝ,
        (∀ i, 0 < ε i ∧ ∀ z ∈ P, dist z i.1 < ε i → h z-δ < seed i z) ∧
      ∃ s : Finset I,
        P ⊆ ⋃ i ∈ s, Metric.ball i.1 (ε i) ∧
      ∃ v0 : PParabolic.Space n × ℝ → ℝ,
        v0 = (fun z => Finset.univ.sup'
          (Finset.univ_nonempty : (Finset.univ : Finset (Option {i : I // i ∈ s})).Nonempty)
          (fun j => match j with
            | none => m
            | some i => seed i.1 z)) ∧
        ContinuousOn v0 C ∧
        PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b) v0 ∧
        (∀ z ∈ C, (v0 z : EReal) ≤ u z) ∧
        (∀ z ∈ P, h z-δ ≤ v0 z) ∧
        (∀ z ∈ P, ∃ i ∈ s, dist z i.1 < ε i ∧ h z-δ < seed i z) := by
  classical
  dsimp only
  let D : Set (PParabolic.Space n) := ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)
  let C : Set (PParabolic.Space n × ℝ) := closure D ×ˢ Icc a b
  let P : Set (PParabolic.Space n × ℝ) := (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)
  let I := {z : PParabolic.Space n × ℝ // z ∈ P}
  have hDopen : IsOpen D := isOpen_iUnion (fun j =>
    PParabolic.Equation.Internal.Comparison.spatialBox_isOpen (lo j) (hi j))
  have hDcompact : IsCompact (closure D) := by
    have hboxes : IsCompact (⋃ j, closure (PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j))) :=
      isCompact_iUnion (fun j => PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact (lo j) (hi j))
    apply hboxes.of_isClosed_subset isClosed_closure
    apply closure_minimal
    · intro x hx
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion.mpr ⟨j,subset_closure hj⟩
    · exact hboxes.isClosed
  have hDb : Bornology.IsBounded D := hDcompact.isBounded.subset subset_closure
  have hPcompact : IsCompact P := by
    dsimp only [P]
    exact (hDcompact.prod isCompact_singleton).union
      ((hDcompact.of_isClosed_subset isClosed_frontier frontier_subset_closure).prod isCompact_Icc)
  have hCcompact : IsCompact C := by
    dsimp only [C]
    exact hDcompact.prod isCompact_Icc
  have hSeed : ∀ i : I, ∃ v : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn v C ∧ PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b) v ∧
      (∀ z ∈ C, (v z : EReal) ≤ u z) ∧ h i.1-δ < v i.1 ∧
((i.1.1 ∈ D ∧ i.1.2 = a ∧
        ∃ (r η A L : ℝ),
          0 < r ∧ 0 < η ∧ 0 ≤ A ∧ 0 ≤ L ∧ a+η ≤ b ∧
          closure {x : PParabolic.Space n | PParabolic.spatialLength (x-i.1.1) < r} ⊆ D ∧
          (∀ w ∈ closure {x : PParabolic.Space n | PParabolic.spatialLength (x-i.1.1) < r} ×ˢ Icc a (a+η),
            ((h (i.1.1,a)-δ/2 : ℝ) : EReal) < u w) ∧
          h (i.1.1,a)-δ/2-δ/8-m ≤ A*r^(p.val/(p.val-1)) ∧
          (n:ℝ)*(A*(p.val/(p.val-1)))^(p.val-1) ≤ L ∧
          h (i.1.1,a)-δ/2-δ/8-m ≤ L*η ∧
          1 < p.val/(p.val-1) ∧
          v = (fun w => h (i.1.1,a)-δ/2-δ/8-
            PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p i.1.1 a A L w)) ∨
      (i.1.1 ∈ frontier D ∧ i.1.2 ∈ Icc a b ∧
        ∃ (r η : ℝ), 0 < r ∧ 0 < η ∧
          (∃ y ∈ D, y ≠ i.1.1 ∧ r < PParabolic.spatialLength (y-i.1.1)) ∧
          (∀ w ∈ closure D ×ˢ Icc a b,
            PParabolic.spatialLength (w.1-i.1.1) ≤ r →
            w.2 ∈ Icc (i.1.2-η) (i.1.2+η) →
            ((h (i.1.1,i.1.2)-δ/2 : ℝ) : EReal) < u w) ∧
          ∃ (hD : IsOpen D) (hDb : Bornology.IsBounded D)
            (hLip : PParabolic.Analysis.HasLipschitzBoundary D) (B : PParabolic.FunctionSpaces.W1pFunction D p.q)
            (cap : PParabolic.Space n → ℝ) (β L A : ℝ),
            PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D hD hDb hLip B ∧
            cap =ᵐ[volume.restrict D] B.toFun ∧
            ContinuousOn cap (closure D) ∧ cap i.1.1 = 0 ∧
            (∀ y ∈ closure D, 0 ≤ cap y) ∧
            (∀ y ∈ closure D \ PParabolic.Elliptic.Internal.Comparison.centeredBall i.1.1 r, 0 < cap y) ∧
            (∃ xMin ∈ closure D \ PParabolic.Elliptic.Internal.Comparison.centeredBall i.1.1 r,
              β = cap xMin ∧ 0 < β ∧
              ∀ y ∈ closure D \ PParabolic.Elliptic.Internal.Comparison.centeredBall i.1.1 r, β ≤ cap y) ∧
            0 ≤ L ∧ h (i.1.1,i.1.2)-δ/2-δ/8-m ≤ L*η ∧ 0 ≤ A ∧
            L ≤ A^(p.val-1) ∧ h (i.1.1,i.1.2)-δ/2-δ/8-m ≤ A*β ∧
            v = (fun w => h (i.1.1,i.1.2)-δ/2-δ/8-
              A*cap w.1-L*|w.2-i.1.2|) ∧
            (∀ w ∈ closure D ×ˢ Icc a b,
              PParabolic.spatialLength (w.1-i.1.1) ≤ r →
              w.2 ∈ Icc (i.1.2-η) (i.1.2+η) →
              v w < h (i.1.1,i.1.2)-δ/2) ∧
            (∀ w ∈ closure D ×ˢ Icc a b,
              ¬ (PParabolic.spatialLength (w.1-i.1.1) ≤ r ∧
                w.2 ∈ Icc (i.1.2-η) (i.1.2+η)) → v w ≤ m) ∧
            (∀ ext : PParabolic.Space n → ℝ, EqOn ext cap (closure D) →
              PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b)
                (fun w => h (i.1.1,i.1.2)-δ/2-δ/8-
                  A*ext w.1-L*|w.2-i.1.2|)) ∧
            h (i.1.1,i.1.2)-δ < v (i.1.1,i.1.2) ∧
            v (i.1.1,i.1.2) = h (i.1.1,i.1.2)-5*δ/8)) := by
    intro i
    simpa only [C,D,P] using exists_dc2_boundary_seed hn p lo hi hbox hfaces hDb a b hab U hU
      (by simpa [D] using hKU) u hu h hh hbd δ m hδ hm i.1 i.2
  let seed : I → PParabolic.Space n × ℝ → ℝ := fun i => Classical.choose (hSeed i)
  have hSeedSpec (i : I) := Classical.choose_spec (hSeed i)
  have hSeedCont (i : I) : ContinuousOn (seed i) C := (hSeedSpec i).1
  have hSeedWeak (i : I) :
      PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b) (seed i) :=
    (hSeedSpec i).2.1
  have hSeedOrder (i : I) : ∀ z ∈ C, (seed i z : EReal) ≤ u z :=
    (hSeedSpec i).2.2.1
  have hSeedStrict (i : I) : h i.1-δ < seed i i.1 := (hSeedSpec i).2.2.2.1
  have hSeedSource (i : I) := (hSeedSpec i).2.2.2.2
  have hRadius (i : I) : ∃ ε : ℝ, 0 < ε ∧
      ∀ z ∈ P, dist z i.1 < ε → h z-δ < seed i z := by
    have hiC : i.1 ∈ C := by
      rcases Set.mem_or_mem_of_mem_union i.2 with hbot | hlat
      · rcases Set.mem_prod.mp hbot with ⟨hx,ht⟩
        have hta : i.1.2 = a := Set.mem_singleton_iff.mp ht
        exact ⟨hx, calc a = i.1.2 := hta.symm
                        _ ≤ i.1.2 := le_rfl,
          calc i.1.2 = a := hta
               _ ≤ b := hab.le⟩
      · rcases Set.mem_prod.mp hlat with ⟨hx,ht⟩
        exact ⟨frontier_subset_closure hx,ht.1,ht.2⟩
    let f : PParabolic.Space n × ℝ → ℝ := fun z => seed i z-h z
    have hf : ContinuousOn f C := (hSeedCont i).sub hh
    have hstrict : -δ < f i.1 := by
      change -δ < seed i i.1 - h i.1
      linarith [hSeedStrict i]
    have hcont : ContinuousWithinAt f C i.1 := hf.continuousWithinAt hiC
    have htarget : Set.Ioi (-δ) ∈ 𝓝 (f i.1) := isOpen_Ioi.mem_nhds hstrict
    have hevent : ∀ᶠ z in 𝓝[C] i.1, -δ < f z := hcont.eventually htarget
    obtain ⟨V,hV,hgood⟩ := Filter.Eventually.exists_mem hevent
    obtain ⟨N,hN,hinter⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hV
    obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hN
    refine ⟨ε,hε,?_⟩
    intro z hzP hdist
    have hzC : z ∈ C := by
      rcases Set.mem_or_mem_of_mem_union hzP with hbot | hlat
      · rcases Set.mem_prod.mp hbot with ⟨hx,ht⟩
        have hta : z.2 = a := Set.mem_singleton_iff.mp ht
        exact ⟨hx, calc a = z.2 := hta.symm
                        _ ≤ z.2 := le_rfl,
          calc z.2 = a := hta
               _ ≤ b := hab.le⟩
      · rcases Set.mem_prod.mp hlat with ⟨hx,ht⟩
        exact ⟨frontier_subset_closure hx,ht.1,ht.2⟩
    have hzV : z ∈ V := hinter ⟨hball hdist,hzC⟩
    have hgoodz := hgood z hzV
    dsimp [f] at hgoodz
    linarith
  let ε : I → ℝ := fun i => Classical.choose (hRadius i)
  have hRadiusSpec (i : I) := Classical.choose_spec (hRadius i)
  have hεpos (i : I) : 0 < ε i := (hRadiusSpec i).1
  have hεgood (i : I) : ∀ z ∈ P, dist z i.1 < ε i → h z-δ < seed i z :=
    (hRadiusSpec i).2
  have hcover : P ⊆ ⋃ i : I, Metric.ball i.1 (ε i) := by
    intro z hz
    refine Set.mem_iUnion.mpr ⟨⟨z,hz⟩,?_⟩
    change dist z z < ε ⟨z,hz⟩
    exact Metric.mem_ball_self (hεpos ⟨z,hz⟩)
  obtain ⟨s,hscover⟩ := hPcompact.elim_finite_subcover
    (fun i : I => Metric.ball i.1 (ε i))
    (fun i => Metric.isOpen_ball)
    hcover
  let J := Option {i : I // i ∈ s}
  let W : J → PParabolic.Space n × ℝ → ℝ := fun j => match j with
    | none => fun _ => m
    | some i => seed i.1
  have hconstFlux : (n:ℝ)*(0*(p.val/(p.val-1)))^(p.val-1) ≤ (0:ℝ) := by
    have hp : 0 < p.val-1 := sub_pos.mpr p.one_lt
    simp [Real.zero_rpow (ne_of_gt hp)]
  have hconstUniv := PParabolic.Equation.Internal.Comparison.constant_sub_bottomPowerBarrier_subsolution
    p (0 : PParabolic.Space n) a 0 0 m (by norm_num) hconstFlux
  have hconstWeak : PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b)
      (fun _ : PParabolic.Space n × ℝ => m) := by
    simpa [PParabolic.Equation.Internal.Comparison.bottomPowerBarrier] using
      PParabolic.IsWeakSubsolution.Internal.mono_source hconstUniv (subset_univ _)
  have hWcontClosed : ∀ j : J, ContinuousOn (W j) C := by
    intro j
    cases j with
    | none => exact continuousOn_const
    | some i => exact hSeedCont i.1
  have hWcontOpen : ∀ j : J, ContinuousOn (W j) (D ×ˢ Ioo a b) := by
    intro j
    exact hWcontClosed j |>.mono (by
      intro z hz
      exact ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩)
  have hWweak : ∀ j : J,
      PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b) (W j) := by
    intro j
    cases j with
    | none => simpa only [W] using hconstWeak
    | some i => simpa only [W] using hSeedWeak i.1
  have hmax := PParabolic.Dirichlet.Internal.LocalEnergy.Weak.finite_max_subsolution_closed_continuity
    p D a b hDopen hab W hWcontOpen hWweak
  let v0 : PParabolic.Space n × ℝ → ℝ := fun z =>
    Finset.univ.sup' Finset.univ_nonempty (fun j : J => W j z)
  have hv0closed : ContinuousOn v0 C := by
    dsimp only [v0]
    exact hmax.2.2 hWcontClosed
  have hv0weak : PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b) v0 := by
    dsimp only [v0]
    exact hmax.2.1
  have hv0le : ∀ z ∈ C, (v0 z : EReal) ≤ u z := by
    intro z hz
    obtain ⟨j,hj,hsup⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j : J => W j z)
    have hsupp : v0 z = W j z := by
      simpa only [v0] using hsup
    rw [hsupp]
    cases j with
    | none => exact (hm z hz).le
    | some i => exact hSeedOrder i.1 z hz
  have hv0boundary : ∀ z ∈ P, h z-δ ≤ v0 z := by
    intro z hz
    have hzcover := hscover hz
    rcases Set.mem_iUnion.mp hzcover with ⟨i,hi⟩
    rcases Set.mem_iUnion.mp hi with ⟨his,hball⟩
    let i' : {i : I // i ∈ s} := ⟨i,his⟩
    have hstrict := hεgood i z hz (by simpa [Metric.mem_ball] using hball)
    have hterm : seed i z ≤ v0 z := by
      dsimp only [v0,W]
      change W (some i') z ≤ Finset.univ.sup' Finset.univ_nonempty
        (fun j : J => W j z)
      exact Finset.le_sup' (fun j : J => W j z) (Finset.mem_univ (some i'))
    exact hstrict.le.trans hterm
  have hselected : ∀ z ∈ P, ∃ i ∈ s,
      dist z i.1 < ε i ∧ h z-δ < seed i z := by
    intro z hz
    have hzcover := hscover hz
    rcases Set.mem_iUnion.mp hzcover with ⟨i,hi⟩
    rcases Set.mem_iUnion.mp hi with ⟨his,hball⟩
    have hdist : dist z i.1 < ε i := by
      simpa [Metric.mem_ball] using hball
    exact ⟨i,his,hdist,hεgood i z hz hdist⟩
  have hv0formula : v0 = (fun z => Finset.univ.sup'
      (Finset.univ_nonempty : (Finset.univ : Finset (Option {i : I // i ∈ s})).Nonempty)
      (fun j => match j with
        | none => m
        | some i => seed i.1 z)) := by
    funext z
    change Finset.univ.sup'
        (Finset.univ_nonempty : (Finset.univ : Finset J).Nonempty)
        (fun j : J => W j z) =
      Finset.univ.sup'
        (Finset.univ_nonempty : (Finset.univ : Finset J).Nonempty)
        (fun j : J => match j with
          | none => m
          | some i => seed i.1 z)
    apply congrArg (Finset.univ.sup'
      (Finset.univ_nonempty : (Finset.univ : Finset J).Nonempty))
    funext j
    cases j <;> rfl
  refine ⟨seed,?_,?_,ε,?_,s,hscover,v0,hv0formula,hv0closed,hv0weak,
    hv0le,hv0boundary,hselected⟩
  · intro i
    exact ⟨hSeedCont i,hSeedWeak i,hSeedOrder i,hSeedStrict i⟩
  · exact hSeedSource
  · intro i
    exact ⟨hεpos i,hεgood i⟩

/-- Boundary seed for finite-box data and a superparabolic function. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.db_dc2_boundary_seed {n N : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (lo hi : Fin N → PParabolic.Space n) (hbox : ∀ j i, lo j i < hi j i)
    (hfaces : ∀ i, Function.Injective (fun q : Fin N × Bool =>
      if q.2 then hi q.1 i else lo q.1 i))
    (a b : ℝ) (hab : a < b)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (hKU : closure ((⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Ioo a b) ⊆ U)
    (u : PParabolic.Space n × ℝ → EReal) (hu : PParabolic.IsSuperparabolic p U u)
    (h : PParabolic.Space n × ℝ → ℝ)
    (hh : ContinuousOn h
      (closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b))
    (hbd : ∀ z ∈ (closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ {a}) ∪
      (frontier (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b),
      (h z : EReal) ≤ u z)
    (δ : ℝ) (hδ : 0 < δ) :
    let D : Set (PParabolic.Space n) := ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)
    let C : Set (PParabolic.Space n × ℝ) := closure D ×ˢ Icc a b
    let P : Set (PParabolic.Space n × ℝ) :=
      (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)
    ∃ v0 : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn v0 C ∧
      PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b) v0 ∧
      (∀ z ∈ C, (v0 z : EReal) ≤ u z) ∧
      (∀ z ∈ P, h z-δ ≤ v0 z) := by
  classical
  dsimp only
  let D : Set (PParabolic.Space n) := ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)
  let C : Set (PParabolic.Space n × ℝ) := closure D ×ˢ Icc a b
  let P : Set (PParabolic.Space n × ℝ) := (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)
  have hclosure : closure (D ×ˢ Ioo a b) = C := by
    dsimp only [C]
    rw [closure_prod_eq, closure_Ioo hab.ne]
  have hKU' : closure D ×ˢ Icc a b ⊆ U := by
    change C ⊆ U
    rw [← hclosure]
    exact hKU
  have hEreal := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.db_ereal_data hn p lo hi hbox hfaces a b hab U hU u hu
    hKU h hbd δ hδ
  dsimp only [D,C,P] at hEreal
  by_cases hDempty : D = ∅
  ·
    have hDemptyUnion : (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) = ∅ := by
      simpa only [D] using hDempty
    let v0 : PParabolic.Space n × ℝ → ℝ := fun _ => 0
    have hflux0 : (n:ℝ)*(0*(p.val/(p.val-1)))^(p.val-1) ≤ (0:ℝ) := by
      have hp : 0 < p.val-1 := sub_pos.mpr p.one_lt
      simp [Real.zero_rpow (ne_of_gt hp)]
    have hweakU := PParabolic.Equation.Internal.Comparison.constant_sub_bottomPowerBarrier_subsolution
      p (0 : PParabolic.Space n) a 0 0 0 (by norm_num) hflux0
    have hweak : PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b) v0 := by
      simpa [v0, PParabolic.Equation.Internal.Comparison.bottomPowerBarrier] using
        PParabolic.IsWeakSubsolution.Internal.mono_source hweakU (subset_univ _)
    refine ⟨v0,?_,hweak,?_,?_⟩
    · exact continuousOn_const
    · intro z hz
      rcases Set.mem_prod.mp hz with ⟨hx, _⟩
      rw [hDemptyUnion] at hx
      simp at hx
    · intro z hz
      rcases Set.mem_or_mem_of_mem_union hz with hbot | hlat
      · rcases Set.mem_prod.mp hbot with ⟨hx, _⟩
        rw [hDemptyUnion] at hx
        simp at hx
      · rcases Set.mem_prod.mp hlat with ⟨hx, _⟩
        have hfrontEmpty : frontier (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) = ∅ := by
          rw [hDemptyUnion]
          simp [frontier]
        rw [hfrontEmpty] at hx
        simp at hx
  · have hDne : D.Nonempty := by
      by_contra hnon
      exact hDempty (Set.not_nonempty_iff_eq_empty.mp hnon)
    obtain ⟨m,_hmininf,hm⟩ := hEreal.1.2.1 hDne
    have hm' : ∀ z ∈ closure D ×ˢ Icc a b, (m : EReal) < u z := by
      intro z hz
      apply hm z
      rw [hclosure]
      exact hz
    obtain ⟨seed,hseedSpec,hseedSource,ε,hεSpec,s,hsCover,v0,hv0formula,hv0Cont,hv0Weak,
      hv0Order,hv0Boundary,hselected⟩ := Wiener.Resolutivity.Dirichlet.db_dc2_finite_max hn p lo hi hbox hfaces a b hab U hU
        hKU' u hu h hh hbd δ hδ m hm'
    exact ⟨v0,hv0Cont,hv0Weak,hv0Order,hv0Boundary⟩

end Wiener.Resolutivity.Dirichlet
