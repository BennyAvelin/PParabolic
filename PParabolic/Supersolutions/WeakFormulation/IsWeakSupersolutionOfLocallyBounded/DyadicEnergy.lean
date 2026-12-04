/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Supersolutions.WeakFormulation.IsWeakSupersolutionOfLocallyBounded.BoxFrame
public import PParabolic.Supersolutions.WeakFormulation.IsWeakSupersolutionOfLocallyBounded.DyadicCells
public import PParabolic.Analysis.Geometry.DyadicCellIndices
public import PParabolic.Analysis.Geometry.ComparisonGeometry
public import PParabolic.Equation.Weak.Basic.Definitions
public import PParabolic.Equation.Weak.RawOpen
public import PParabolic.FunctionSpaces.Sobolev.SobolevWitness

import PParabolic.Analysis.Measure.CoordinateHyperplanes
import PParabolic.FunctionSpaces.Sobolev.AffineCellPoincare
import PParabolic.FunctionSpaces.Sobolev.AffineCellTrace
import PParabolic.Analysis.SmoothCompactApproximation
import PParabolic.Equation.Weak.Locality.OpenCover
import PParabolic.Regularity.Singular.GoodBottomComparisonSource
import PParabolic.FunctionSpaces.Sobolev.Truncation.LocalCompactSupport
import PParabolic.Equation.Weak.ContinuousSubsolutionMaximum
import PParabolic.Equation.ExplicitSolutions.BottomPowerCalculus
import PParabolic.Regularity.WeakConvergence.BoundedSupersolutionLimit
import PParabolic.Regularity.Power.JointCutoff
import PParabolic.Analysis.FiniteGrid
import PParabolic.Supersolutions.WeakFormulation.IsWeakSupersolutionOfLocallyBounded.DyadicGridEquation
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Proof-specific dyadic cutoff and shrinking energy estimates for the
locally bounded weak supersolution argument.-/

@[expose] public section
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal

namespace PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded

private theorem exists_inner_cell_level {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} (B : LocalBoxFrame U v z) :
    ∃ k₀ : ℕ, ∀ k, k₀ ≤ k →
      ∀ i : PParabolic.Analysis.DyadicCellIndex n k,
        (closure (dyadicCellDomain B k i) ∩
          closure (PParabolic.Analysis.Comparison.spatialBox B.innerLo B.innerHi) ≠ ∅) →
        closure (dyadicCellDomain B k i) ⊆
          PParabolic.Analysis.Comparison.spatialBox B.outerLo B.outerHi := by
  obtain ⟨ℓ, hℓ, hside⟩ := B.outer_isCube
  let K := closure (PParabolic.Analysis.Comparison.spatialBox B.innerLo B.innerHi)
  have hK : IsCompact K :=
    PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact B.innerLo B.innerHi
  obtain ⟨δ, hδ, hδK⟩ := hK.exists_cthickening_subset_open
    (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen B.outerLo B.outerHi)
    B.innerClosure_subset_outer
  have hpow : Tendsto (fun k : ℕ => (2 : ℝ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hev : ∀ᶠ k in atTop, ℓ / δ < (2 : ℝ) ^ k :=
    hpow.eventually_gt_atTop (ℓ / δ)
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.1 hev
  refine ⟨k₀, ?_⟩
  intro k hk i hmeet
  have hpowk : ℓ / δ < (2 : ℝ) ^ k := hk₀ k hk
  have hpowcast : ℓ / δ < ((2 ^ k : ℕ) : ℝ) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hpowk
  have hden : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  have hmul : ℓ < δ * ((2 ^ k : ℕ) : ℝ) := by
    have hmul' := (div_lt_iff₀ hδ).mp hpowcast
    nlinarith [hmul']
  have hwidth : ℓ / ((2 ^ k : ℕ) : ℝ) < δ :=
    (div_lt_iff₀ hden).2 hmul
  rcases Set.nonempty_iff_ne_empty.mpr hmeet with ⟨y, hy⟩
  rcases hy with ⟨hyCell, hyK⟩
  intro x hx
  have hxy : dist x y ≤ ℓ / ((2 ^ k : ℕ) : ℝ) := by
    rw [dist_eq_norm]
    apply (pi_norm_le_iff_of_nonneg (div_nonneg hℓ.le (Nat.cast_nonneg _))).2
    intro j
    have hxj := PParabolic.Analysis.Comparison.coordinate_bounds_of_mem_closure_spatialBox
      (dyadicCellLo B k i)
      (dyadicCellHi B k i) j hx
    have hyj := PParabolic.Analysis.Comparison.coordinate_bounds_of_mem_closure_spatialBox
      (dyadicCellLo B k i)
      (dyadicCellHi B k i) j hyCell
    rw [Real.norm_eq_abs, Pi.sub_apply, abs_le]
    have hjwidth := dyadic_cell_width B k i j
    rw [hside j] at hjwidth
    constructor <;> linarith
  have hthick : x ∈ Metric.cthickening δ K :=
    Metric.mem_cthickening_of_dist_le x y δ K hyK
      (le_of_lt (hxy.trans_lt hwidth))
  exact hδK hthick


/-- the actual
positive-part cutoff made from the fixed dyadic fill and one smooth approximation.-/
def dyadicCutoff {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} {hn : 1 ≤ n} {p : PParabolic.Exponent}
    {B : LocalBoxFrame U v z}
    {hv : PParabolic.IsSuperparabolic p U (fun y => (v y : EReal))}
    (F : DyadicFillFamily hn p B hv)
    (vTilde : PParabolic.Space n × ℝ → ℝ) (η : ℝ) (k : ℕ)
    (y : PParabolic.Space n × ℝ) : ℝ :=
  max (vTilde y - F.fill k y - η) 0

/-- the physical
gradient formula for the actual positive-part cutoff.-/
def dyadicCutoffGradient {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} {hn : 1 ≤ n} {p : PParabolic.Exponent}
    {B : LocalBoxFrame U v z}
    {hv : PParabolic.IsSuperparabolic p U (fun y => (v y : EReal))}
    (F : DyadicFillFamily hn p B hv)
    (vTilde : PParabolic.Space n × ℝ → ℝ)
    (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (η : ℝ) (k : ℕ) (y : PParabolic.Space n × ℝ) : PParabolic.Space n :=
  if 0 < vTilde y - F.fill k y - η then
    (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient vTilde y - G k y).toVec
  else 0


/-- the inner closed
time slab lies strictly inside the outer open time interval.-/
theorem inner_closed_time_subset_outer_open_time {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} (B : LocalBoxFrame U v z) :
    Set.Icc B.innerBottomTime B.innerTopTime ⊆ Set.Ioo B.bottomTime B.topTime := by
  intro t ht
  have hinner := B.point_mem_inner
  have hclosure : (z.1, t) ∈ closure
      (PParabolic.Analysis.Comparison.comparisonBox B.innerLo B.innerHi
        B.innerBottomTime B.innerTopTime) := by
    rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure
      B.innerLo B.innerHi B.innerTimePositive]
    exact ⟨subset_closure hinner.1, ht⟩
  have houter := B.innerClosed_subset_outerOpen hclosure
  exact houter.2

/-- a relevant
cell's inner time slab is compactly contained in the working open cylinder.-/
theorem cell_space_time_compact_subset_outer {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} (B : LocalBoxFrame U v z)
    (k : ℕ) (i : PParabolic.Analysis.DyadicCellIndex n k)
    (hspace : closure (dyadicCellDomain B k i) ⊆
      PParabolic.Analysis.Comparison.spatialBox B.outerLo B.outerHi) :
    closure (PParabolic.spaceTimeCylinder
      (dyadicCellDomain B k i)
      B.innerBottomTime B.innerTopTime) ⊆ outerOpen B := by
  have hclosure : closure (PParabolic.spaceTimeCylinder
      (dyadicCellDomain B k i)
      B.innerBottomTime B.innerTopTime) ⊆
        closure (dyadicCellDomain B k i) ×ˢ
          Set.Icc B.innerBottomTime B.innerTopTime := by
    apply closure_minimal _ (isClosed_closure.prod isClosed_Icc)
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    exact ⟨subset_closure hx, ht.1.le, ht.2.le⟩
  intro y hy
  rcases hclosure hy with ⟨hx, ht⟩
  have htime := inner_closed_time_subset_outer_open_time B ht
  rw [outerOpen, PParabolic.Analysis.Comparison.comparisonBox]
  exact ⟨hspace hx, htime.1, htime.2⟩


/-- choose the one
smooth approximation and the one glued gradient family. On every sufficiently
fine cell meeting the inner slab, the actual cutoff has a `W10p` slice
representative for almost every time, with its actual value and gradient.-/
theorem dyadic_fill_cutoff_difference_has_zero_trace {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (B : LocalBoxFrame U v z)
    (hU : IsOpen U)
    (hvcont : ContinuousOn v U)
    (hv : PParabolic.IsSuperparabolic p U (fun y => (v y : EReal)))
    {η : ℝ} (hη : 0 < η) :
    let F := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.dyadicFillFamily hn p B hvcont hv
    ∃ (vTilde : PParabolic.Space n × ℝ → ℝ) (L : Set (PParabolic.Space n × ℝ))
      (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (k₀ : ℕ),
      ContDiff ℝ (⊤ : ℕ∞) vTilde ∧ HasCompactSupport vTilde ∧ IsCompact L ∧
      tsupport vTilde ⊆ L ∧
      (∀ y ∈ outerClosed B, |vTilde y - v y| < η / 2) ∧
      (∀ k, PParabolic.IsWeakSupersolutionWith p (outerOpen B)
        (F.fill k) (G k)) ∧
      (∀ k, k₀ ≤ k → ∀ i : PParabolic.Analysis.DyadicCellIndex n k,
        (closure (dyadicCellDomain B k i) ∩
          closure (PParabolic.Analysis.Comparison.spatialBox B.innerLo B.innerHi) ≠ ∅) →
        ∀ᵐ t ∂volume.restrict (Set.Ioo B.innerBottomTime B.innerTopTime),
          ∃ w : PParabolic.FunctionSpaces.W10pFunction
              (dyadicCellDomain B k i) p.q,
            (w.toW1pFunction.toFun =ᵐ[volume.restrict
                (dyadicCellDomain B k i)]
              (fun x => dyadicCutoff F vTilde η k (x, t))) ∧
            (∀ j, (fun x => w.toW1pFunction.grad x j) =ᵐ[volume.restrict
                (dyadicCellDomain B k i)]
              (fun x => dyadicCutoffGradient F vTilde G η k
                (x, t) j)) ∧
            (∀ᵐ x ∂volume.restrict
                (dyadicCellDomain B k i),
              ‖PParabolic.HilbertVec.ofVec (w.toW1pFunction.grad x)‖ ≤
                ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient vTilde (x, t)‖ +
                ‖G k (x, t)‖)) := by
  dsimp only
  let F := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.dyadicFillFamily hn p B hvcont hv
  obtain ⟨vTilde, L, hTilde, hTildeCompact, hL, hsupport, herr⟩ :=
    PParabolic.Analysis.Internal.exists_contDiff_compactSupport_uniform_approx_on_compact hU
      (outerClosed_isCompact B) B.outerClosed_subset_U
      v hvcont hη
  obtain ⟨G, hG⟩ := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.isWeakSupersolutionWith_of_dyadic_fills
    hn p B hvcont hv
  obtain ⟨k₀, hk₀⟩ := exists_inner_cell_level B
  refine ⟨vTilde, L, G, k₀, hTilde, hTildeCompact, hL, hsupport, ?_, hG, ?_⟩
  · intro y hy
    exact herr y hy
  · intro k hk i hmeet
    have hspace := hk₀ k hk i hmeet
    have hDopen := PParabolic.Equation.Internal.Comparison.spatialBox_isOpen
      (dyadicCellLo B k i)
      (dyadicCellHi B k i)
    have hDcompact := PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact
      (dyadicCellLo B k i)
      (dyadicCellHi B k i)
    let D := dyadicCellDomain B k i
    let a := B.innerBottomTime
    let b := B.innerTopTime
    have hab : a < b := B.innerTimePositive
    have hcl : closure (PParabolic.spaceTimeCylinder D a b) =
        closure D ×ˢ Set.Icc a b := by
      rw [PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo hab.ne]
    have hQ := cell_space_time_compact_subset_outer B k i hspace
    have hQbar : closure D ×ˢ Set.Icc a b ⊆ outerOpen B := by
      rw [← hcl]
      exact hQ
    have hcompact : IsCompact (closure (PParabolic.spaceTimeCylinder D a b)) := by
      rw [hcl]
      exact hDcompact.prod isCompact_Icc
    let smoothGrad : PParabolic.Space n × ℝ → PParabolic.HilbertVec n :=
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient vTilde
    have hTilde1 : ContDiff ℝ 1 vTilde := hTilde.of_le (by simp)
    have hTildeEnergy := (PParabolic.Equation.Internal.Comparison.contDiff_local_energy_carriers
      p univ hTilde1).2.2 D hDopen a b hab hcompact (by intro y hy; exact Set.mem_univ y)
    have hFillEnergy := (hG k).1.2.2 D hDopen hDcompact a b hab hQbar
    have hEnergySub := PParabolic.Equation.Internal.LocalEnergy.Weak.hasEnergyOn_sub
      hDopen (hDcompact.isBounded.subset subset_closure) hTildeEnergy hFillEnergy
    have hEnergy := PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.add_const_bounded
      (hDcompact.isBounded.subset subset_closure) hEnergySub (-η)
    have hEnergyRaw : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b
        (fun y => vTilde y - F.fill k y - η) (fun y => smoothGrad y - G k y) := by
      simpa [D, dyadicCellDomain, smoothGrad, F,
        sub_eq_add_neg, add_assoc] using hEnergy
    letI d3CutoffFiniteSpace : IsFiniteMeasure (volume.restrict D) :=
      isFiniteMeasure_restrict.mpr
        ((hDcompact.isBounded.subset subset_closure).measure_lt_top.ne)
    letI d3CutoffFiniteTime : IsFiniteMeasure (volume.restrict (Set.Ioo a b)) :=
      isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
    have hvalueSections := PParabolic.Analysis.Internal.ae_memLp_sections p hEnergyRaw.value_memLp
    have hgradSections := PParabolic.Analysis.Internal.ae_memLp_sections p hEnergyRaw.gradient_memLp
    have htimeMem : ∀ᵐ t ∂volume.restrict (Set.Ioo a b), t ∈ Set.Ioo a b :=
      ae_restrict_mem isOpen_Ioo.measurableSet
    filter_upwards [htimeMem, hvalueSections, hgradSections, hEnergyRaw.weakGradient]
      with t ht hvalue hgrad hweak
    let raw : PParabolic.Space n → ℝ := fun x => vTilde (x, t) - F.fill k (x, t) - η
    let rawGrad : PParabolic.Space n → PParabolic.Space n :=
      fun x j => (smoothGrad (x, t) - G k (x, t)) j
    let base : PParabolic.FunctionSpaces.W1pFunction D p.q :=
      { toFun := raw
        grad := rawGrad
        memLp := by simpa [raw] using hvalue
        gradMemLp := by
          intro j
          simpa [rawGrad] using hgrad.eval_piLp j
        hasWeakGradient := by
          simpa [raw, rawGrad] using hweak }
    let positive := PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartW1p
      p hDopen base
    have hfillCont : ContinuousOn (fun x => F.fill k (x, t)) (closure D) := by
      apply (F.continuous k).comp (continuousOn_id.prodMk continuousOn_const)
      · intro x hx
        have htimeOuter :=
          inner_closed_time_subset_outer_open_time B
            ⟨ht.1.le, ht.2.le⟩
        exact dyadic_cell_closed_subset_outer B k i
          ⟨hx, htimeOuter.1.le, htimeOuter.2.le⟩
    have hrawCont' : ContinuousOn raw (closure D) := by
      dsimp [raw]
      have hvt : Continuous (fun x => vTilde (x, t)) :=
        hTilde.continuous.comp (continuous_id.prodMk continuous_const)
      exact (hvt.continuousOn.sub hfillCont).sub continuousOn_const
    have hKclosed : IsClosed (closure D ∩ raw ⁻¹' Set.Ici (0 : ℝ)) :=
      hrawCont'.preimage_isClosed_of_isClosed isClosed_closure isClosed_Ici
    let K : Set (PParabolic.Space n) := closure D ∩ raw ⁻¹' Set.Ici (0 : ℝ)
    have hKcompact : IsCompact K :=
      hDcompact.of_isClosed_subset hKclosed (by intro x hx; exact hx.1)
    have hKsubset : K ⊆ D := by
      intro x hxK
      by_contra hnotD
      have hfrontCell : x ∈ frontier
          (PParabolic.Analysis.Comparison.spatialBox
            (dyadicCellLo B k i)
            (dyadicCellHi B k i)) := by
        rw [hDopen.frontier_eq]
        exact ⟨by simpa [D, dyadicCellDomain] using hxK.1,
          by simpa [D, dyadicCellDomain] using hnotD⟩
      have hfront : x ∈ frontier D := by
        simpa [D, dyadicCellDomain] using hfrontCell
      have htimeOuter :=
        inner_closed_time_subset_outer_open_time B
          ⟨ht.1.le, ht.2.le⟩
      have htime : t ∈ Set.Icc B.bottomTime B.topTime :=
        ⟨htimeOuter.1.le, htimeOuter.2.le⟩
      have hface : (x, t) ∈ dyadicCellFace B k i := by
        change (x, t) ∈ PParabolic.Analysis.Comparison.comparisonBoundary
          (dyadicCellLo B k i)
          (dyadicCellHi B k i) B.bottomTime B.topTime
        exact Or.inr ⟨hfront, htime⟩
      have houter : (x, t) ∈ outerClosed B :=
        dyadic_cell_closed_subset_outer B k i
          ⟨hxK.1, htime.1, htime.2⟩
      have hfaceEq := F.face_eq k i (x, t) hface
      have herrx := herr (x, t) houter
      have hneg : raw x < 0 := by
        dsimp [raw]
        rw [hfaceEq]
        have hupper : vTilde (x, t) - v (x, t) < η / 2 := (abs_lt.mp herrx).2
        linarith
      exact (not_le_of_gt hneg) hxK.2
    have hsupportPositive : ∀ x ∈ D, x ∉ K → positive.toFun x = 0 := by
      intro x hxD hxK
      change max (raw x) 0 = 0
      have hnot : ¬ 0 ≤ raw x := by
        intro hnonneg
        exact hxK ⟨subset_closure hxD, hnonneg⟩
      exact max_eq_right (le_of_lt (lt_of_not_ge hnot))
    obtain ⟨w, hwvalue, hwgrad⟩ :=
      PParabolic.FunctionSpaces.Internal.Replacement.Order.exists_w10p_of_local_compactSupport
        p hDopen hKcompact hKsubset positive hsupportPositive
    refine ⟨w, ?_, ?_, ?_⟩
    · have hposvalue : ∀ x, positive.toFun x =
          dyadicCutoff F vTilde η k (x, t) := by
        intro x
        rfl
      filter_upwards [hwvalue] with x hx
      exact hx.trans (hposvalue x)
    · intro j
      have hgradFormula : ∀ x, positive.grad x j =
          dyadicCutoffGradient F vTilde G η k (x, t) j := by
        intro x
        by_cases hx : 0 < vTilde (x, t) - F.fill k (x, t) - η
        · have hx' : η < vTilde (x, t) - F.fill k (x, t) := by linarith
          simp [positive, base, raw, rawGrad,
            PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartW1p,
            dyadicCutoffGradient, hx, hx', smoothGrad,
            PiLp.sub_apply]
        · have hx' : ¬η < vTilde (x, t) - F.fill k (x, t) := by linarith
          simp [positive, base, raw, rawGrad,
            PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartW1p,
            dyadicCutoffGradient, hx, hx', smoothGrad,
            PiLp.sub_apply]
      filter_upwards [hwgrad j] with x hx
      exact hx.trans (hgradFormula x)
    · have hwgradCut : ∀ j, (fun x => w.toW1pFunction.grad x j) =ᵐ[volume.restrict D]
          (fun x => dyadicCutoffGradient F vTilde G η k (x, t) j) := by
        intro j
        have hgradFormula : ∀ x, positive.grad x j =
            dyadicCutoffGradient F vTilde G η k (x, t) j := by
          intro x
          by_cases hx : 0 < vTilde (x, t) - F.fill k (x, t) - η
          · have hx' : η < vTilde (x, t) - F.fill k (x, t) := by linarith
            simp [positive, base, raw, rawGrad,
              PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartW1p,
              dyadicCutoffGradient, hx, hx', smoothGrad,
              PiLp.sub_apply]
          · have hx' : ¬η < vTilde (x, t) - F.fill k (x, t) := by linarith
            simp [positive, base, raw, rawGrad,
              PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartW1p,
              dyadicCutoffGradient, hx, hx', smoothGrad,
              PiLp.sub_apply]
        filter_upwards [hwgrad j] with x hx
        exact hx.trans (hgradFormula x)
      have hwgradAll : ∀ᵐ x ∂volume.restrict D, ∀ j,
          w.toW1pFunction.grad x j =
            dyadicCutoffGradient F vTilde G η k (x, t) j :=
        ae_all_iff.2 hwgradCut
      filter_upwards [hwgradAll] with x hxgrad
      have hvec : PParabolic.HilbertVec.ofVec (w.toW1pFunction.grad x) =
          PParabolic.HilbertVec.ofVec
            (dyadicCutoffGradient F vTilde G η k (x, t)) := by
        apply PiLp.ext
        intro j
        simpa only [PParabolic.HilbertVec.ofVec, PiLp.toLp_apply] using hxgrad j
      rw [hvec]
      by_cases hpos : 0 < vTilde (x, t) - F.fill k (x, t) - η
      · simp [dyadicCutoffGradient, hpos]
        exact norm_sub_le _ _
      · simp [dyadicCutoffGradient, hpos]
        exact add_nonneg (norm_nonneg _) (norm_nonneg _)



private def innerLowerEndpoint {n : ℕ}
    (lo hi : PParabolic.Space n) (i : Fin n) : PParabolic.Space n :=
  fun j => if j = i then lo i else (lo j + hi j) / 2

private def innerUpperEndpoint {n : ℕ}
    (lo hi : PParabolic.Space n) (i : Fin n) : PParabolic.Space n :=
  fun j => if j = i then hi i else (lo j + hi j) / 2

private theorem inner_lower_endpoint_mem_closure {n : ℕ}
    (lo hi : PParabolic.Space n) (hwidth : ∀ j, lo j < hi j) (i : Fin n) :
    innerLowerEndpoint lo hi i ∈
      closure (PParabolic.Analysis.Comparison.spatialBox lo hi) := by
  have hbox : PParabolic.Analysis.Comparison.spatialBox lo hi =
      Set.pi Set.univ (fun j : Fin n => Set.Ioo (lo j) (hi j)) := by
    ext x
    simp [PParabolic.Analysis.Comparison.spatialBox, Set.mem_pi]
  rw [hbox, closure_pi_set]
  apply Set.mem_pi.mpr
  intro j hj
  by_cases hji : j = i
  · subst j
    rw [closure_Ioo (hwidth i).ne]
    simpa [innerLowerEndpoint] using
      (show lo i ∈ Set.Icc (lo i) (hi i) from ⟨le_rfl, (hwidth i).le⟩)
  · rw [closure_Ioo (hwidth j).ne]
    have hmid : lo j ≤ (lo j + hi j) / 2 ∧ (lo j + hi j) / 2 ≤ hi j := by
      constructor <;> linarith [hwidth j]
    simpa [innerLowerEndpoint, hji] using hmid

private theorem inner_upper_endpoint_mem_closure {n : ℕ}
    (lo hi : PParabolic.Space n) (hwidth : ∀ j, lo j < hi j) (i : Fin n) :
    innerUpperEndpoint lo hi i ∈
      closure (PParabolic.Analysis.Comparison.spatialBox lo hi) := by
  have hbox : PParabolic.Analysis.Comparison.spatialBox lo hi =
      Set.pi Set.univ (fun j : Fin n => Set.Ioo (lo j) (hi j)) := by
    ext x
    simp [PParabolic.Analysis.Comparison.spatialBox, Set.mem_pi]
  rw [hbox, closure_pi_set]
  apply Set.mem_pi.mpr
  intro j hj
  by_cases hji : j = i
  · subst j
    rw [closure_Ioo (hwidth i).ne]
    simpa [innerUpperEndpoint] using
      (show hi i ∈ Set.Icc (lo i) (hi i) from ⟨(hwidth i).le, le_rfl⟩)
  · rw [closure_Ioo (hwidth j).ne]
    have hmid : lo j ≤ (lo j + hi j) / 2 ∧ (lo j + hi j) / 2 ≤ hi j := by
      constructor <;> linarith [hwidth j]
    simpa [innerUpperEndpoint, hji] using hmid

private theorem w10p_replace_representatives {n : ℕ}
    {D : Set (PParabolic.Space n)} {q : ℝ≥0∞}
    (w : PParabolic.FunctionSpaces.W10pFunction D q)
    (f : PParabolic.Space n → ℝ) (g : PParabolic.Space n → PParabolic.Space n)
    (hf : w.toW1pFunction.toFun =ᵐ[volume.restrict D] f)
    (hg : ∀ i, (fun x => w.toW1pFunction.grad x i) =ᵐ[volume.restrict D]
      (fun x => g x i)) :
    ∃ w' : PParabolic.FunctionSpaces.W10pFunction D q,
      w'.toW1pFunction.toFun = f ∧ w'.toW1pFunction.grad = g := by
  have hvalueMemLp : MemLp f q (volume.restrict D) :=
    (memLp_congr_ae hf).mp w.toW1pFunction.memLp
  have hgradMemLp : ∀ i, MemLp (fun x => g x i) q (volume.restrict D) := by
    intro i
    exact (memLp_congr_ae (hg i)).mp (w.toW1pFunction.gradMemLp i)
  have hweak : PParabolic.FunctionSpaces.HasWeakGradientOn D f g :=
    PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae
      (hu := w.toW1pFunction.hasWeakGradient) hf hg
  have hvalueApprox (m : ℕ) :
      eLpNorm (fun x => w.approx m x - f x) q (volume.restrict D) =
        eLpNorm (fun x => w.approx m x - w.toW1pFunction.toFun x) q
          (volume.restrict D) := by
    apply eLpNorm_congr_ae
    filter_upwards [hf] with x hx
    simp [hx]
  have hgradApprox (i : Fin n) (m : ℕ) :
      eLpNorm (fun x => (fderiv ℝ (w.approx m) x)
        (PParabolic.FunctionSpaces.Internal.basisVec i) - g x i) q
        (volume.restrict D) =
      eLpNorm (fun x => (fderiv ℝ (w.approx m) x)
        (PParabolic.FunctionSpaces.Internal.basisVec i) -
          w.toW1pFunction.grad x i) q (volume.restrict D) := by
    apply eLpNorm_congr_ae
    filter_upwards [hg i] with x hx
    simp [hx]
  refine ⟨{
    toW1pFunction := {
      toFun := f
      grad := g
      memLp := hvalueMemLp
      gradMemLp := hgradMemLp
      hasWeakGradient := hweak }
    approx := w.approx
    approx_smooth := w.approx_smooth
    approx_hasCompactSupport := w.approx_hasCompactSupport
    approx_support_subset := w.approx_support_subset
    tendsto_approx := ?_
    tendsto_approx_grad := ?_ }, rfl, rfl⟩
  · have hfun :
        (fun m => eLpNorm (fun x => w.approx m x - f x) q
          (volume.restrict D)) =
        (fun m => eLpNorm (fun x => w.approx m x - w.toW1pFunction.toFun x) q
          (volume.restrict D)) := funext hvalueApprox
    rw [hfun]
    exact w.tendsto_approx
  · intro i
    have hfun :
        (fun m => eLpNorm (fun x => (fderiv ℝ (w.approx m) x)
          (PParabolic.FunctionSpaces.Internal.basisVec i) - g x i) q
          (volume.restrict D)) =
        (fun m => eLpNorm (fun x => (fderiv ℝ (w.approx m) x)
          (PParabolic.FunctionSpaces.Internal.basisVec i) -
            w.toW1pFunction.grad x i) q (volume.restrict D)) := funext (hgradApprox i)
    rw [hfun]
    exact w.tendsto_approx_grad i

private theorem dyadic_cell_eq_affine {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} (B : LocalBoxFrame U v z)
    (k : ℕ) (i : PParabolic.Analysis.DyadicCellIndex n k)
    {ℓ₀ : ℝ} (hℓ₀ : 0 < ℓ₀)
    (hside : ∀ j, B.outerHi j - B.outerLo j = ℓ₀) :
    dyadicCellDomain B k i =
      PParabolic.FunctionSpaces.affineCell
        (dyadicCellLo B k i)
        (ℓ₀ / ((2 ^ k : ℕ) : ℝ)) := by
  let c := dyadicCellLo B k i
  let d := ℓ₀ / ((2 ^ k : ℕ) : ℝ)
  have hd : 0 < d := div_pos hℓ₀ (by positivity)
  have hwidth : ∀ j,
      dyadicCellHi B k i j - c j = d := by
    intro j
    rw [dyadic_cell_width, hside]
  have hupper : ∀ j, dyadicCellHi B k i j = c j + d := by
    intro j
    linarith [hwidth j]
  ext x
  rw [dyadicCellDomain,
    PParabolic.FunctionSpaces.affineCell]
  change (∀ j, c j < x j ∧ x j < dyadicCellHi B k i j) ↔
    x ∈ PParabolic.Equation.LocalEnergy.Scaling.affineSpace c d ''
      PParabolic.FunctionSpaces.unitCube
  constructor
  · intro hx
    let y : PParabolic.Space n := d⁻¹ • (x - c)
    have hy : y ∈ PParabolic.FunctionSpaces.unitCube := by
      simp only [PParabolic.FunctionSpaces.unitCube, Set.mem_pi, Set.mem_univ,
        y, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
      intro j _
      have hxj := hx j
      rw [hupper j] at hxj
      constructor
      · exact mul_pos (inv_pos.mpr hd) (sub_pos.mpr hxj.1)
      · have hsub : x j - c j < d := by linarith [hxj.2]
        have hdiv : (x j - c j) / d < 1 := (div_lt_one hd).2 hsub
        simpa [div_eq_mul_inv, mul_comm] using hdiv
    refine ⟨y, hy, ?_⟩
    ext j
    simp [y, PParabolic.Equation.LocalEnergy.Scaling.affineSpace,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [ne_of_gt hd]
    ring
  · rintro ⟨y, hy, rfl⟩
    intro j
    have hyj : 0 < y j ∧ y j < 1 := by
      have := (Set.mem_pi.mp (by
        simpa only [PParabolic.FunctionSpaces.unitCube] using hy)) j (Set.mem_univ j)
      simpa using this
    simp only [PParabolic.Equation.LocalEnergy.Scaling.affineSpace,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hupper j]
    constructor
    · nlinarith [mul_pos hd hyj.1]
    · have hmul := mul_lt_mul_of_pos_left hyj.2 hd
      nlinarith

private theorem exact_cell_slices {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} {hn : 1 ≤ n} {p : PParabolic.Exponent}
    {hv : PParabolic.IsSuperparabolic p U (fun y => (v y : EReal))}
    {B : LocalBoxFrame U v z} {η a b ℓ : ℝ}
    {F : DyadicFillFamily hn p B hv}
    {vTilde : PParabolic.Space n × ℝ → ℝ}
    {G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (k : ℕ) (i : PParabolic.Analysis.DyadicCellIndex n k)
    (hCellEq : dyadicCellDomain B k i =
      PParabolic.FunctionSpaces.affineCell
        (dyadicCellLo B k i) ℓ)
    (hSlices : ∀ᵐ t ∂volume.restrict (Set.Ioo a b),
      ∃ w : PParabolic.FunctionSpaces.W10pFunction
          (dyadicCellDomain B k i) p.q,
        (w.toW1pFunction.toFun =ᵐ[volume.restrict
            (dyadicCellDomain B k i)]
          (fun x => PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.dyadicCutoff F vTilde η k (x, t))) ∧
        (∀ j, (fun x => w.toW1pFunction.grad x j) =ᵐ[volume.restrict
            (dyadicCellDomain B k i)]
          (fun x => PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.dyadicCutoffGradient
            F vTilde G η k (x, t) j))) :
    ∀ᵐ t ∂volume.restrict (Set.Ioo a b),
      ∃ w : PParabolic.FunctionSpaces.W10pFunction
          (PParabolic.FunctionSpaces.affineCell
            (dyadicCellLo B k i) ℓ) p.q,
        w.toW1pFunction.toFun =
          (fun x => PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.dyadicCutoff F vTilde η k (x, t)) ∧
        w.toW1pFunction.grad =
          (fun x => PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.dyadicCutoffGradient
            F vTilde G η k (x, t)) := by
  have hSlices' := hSlices
  rw [hCellEq] at hSlices'
  filter_upwards [hSlices'] with t ht
  obtain ⟨w, hvalue, hgrad⟩ := ht
  obtain ⟨w', hw', hg'⟩ := w10p_replace_representatives w
    (fun x => PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.dyadicCutoff F vTilde η k (x, t))
    (fun x => PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.dyadicCutoffGradient
      F vTilde G η k (x, t)) hvalue hgrad
  exact ⟨w', hw', hg'⟩

private theorem ae_away_from_dyadic_cuts {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} (B : LocalBoxFrame U v z)
    (k : ℕ) :
    ∀ᵐ y ∂(volume : Measure (PParabolic.Space n × ℝ)),
      ∀ j : Fin n, ∀ q : Fin (2 ^ k), 0 < q.val →
      y.1 j ≠ B.outerLo j + (B.outerHi j - B.outerLo j) *
        (q.val : ℝ) / ((2 ^ k : ℕ) : ℝ) := by
  classical
  apply (ae_all_iff).2
  intro j
  apply (ae_all_iff).2
  intro q
  by_cases hq : 0 < q.val
  · have hnull := PParabolic.Analysis.volume_spacetime_coordinate_hyperplane j
      (B.outerLo j + (B.outerHi j - B.outerLo j) *
        (q.val : ℝ) / ((2 ^ k : ℕ) : ℝ))
    have hae : ∀ᵐ y : PParabolic.Space n × ℝ ∂volume,
        y.1 j ≠ B.outerLo j + (B.outerHi j - B.outerLo j) *
          (q.val : ℝ) / ((2 ^ k : ℕ) : ℝ) := by
      rw [ae_iff]
      simpa using hnull
    filter_upwards [hae] with y hy
    intro _
    exact hy
  · filter_upwards [] with y
    exact fun hpos => (hq hpos).elim

private def relevantCells {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} (B : LocalBoxFrame U v z)
    (k : ℕ) : Finset (PParabolic.Analysis.DyadicCellIndex n k) :=
  Finset.univ.filter fun i =>
    closure (dyadicCellDomain B k i) ∩
      closure (PParabolic.Analysis.Comparison.spatialBox B.innerLo B.innerHi) ≠ ∅

private def cellSlab {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} (B : LocalBoxFrame U v z)
    (k : ℕ) (i : PParabolic.Analysis.DyadicCellIndex n k) :
    Set (PParabolic.Space n × ℝ) :=
  PParabolic.spaceTimeCylinder (dyadicCellDomain B k i)
    B.innerBottomTime B.innerTopTime

private def selectedCellUnion {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} (B : LocalBoxFrame U v z)
    (k : ℕ) : Set (PParabolic.Space n × ℝ) :=
  ⋃ i ∈ relevantCells B k, cellSlab B k i

private theorem cell_slabs_pairwise_disjoint {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} (B : LocalBoxFrame U v z)
    (k : ℕ) :
    (↑(relevantCells B k) : Set
      (PParabolic.Analysis.DyadicCellIndex n k)).Pairwise
      (fun i j => Disjoint (cellSlab B k i) (cellSlab B k j)) := by
  intro i hi j hj hij
  rw [Set.disjoint_left]
  rintro ⟨x, t⟩ hx hy
  change x ∈ dyadicCellDomain B k i ∧
      t ∈ Set.Ioo B.innerBottomTime B.innerTopTime at hx
  change x ∈ dyadicCellDomain B k j ∧
      t ∈ Set.Ioo B.innerBottomTime B.innerTopTime at hy
  have hspace := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.cell_domains_disjoint_of_ne B k hij
  exact (Set.disjoint_left.mp hspace) hx.1 hy.1

private theorem cell_slabs_measurable {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} (B : LocalBoxFrame U v z)
    (k : ℕ) (i : PParabolic.Analysis.DyadicCellIndex n k) :
    MeasurableSet (cellSlab B k i) := by
  change MeasurableSet
    (PParabolic.spaceTimeCylinder (dyadicCellDomain B k i)
      B.innerBottomTime B.innerTopTime)
  exact (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen
    (dyadicCellLo B k i)
    (dyadicCellHi B k i)).prod isOpen_Ioo |>.measurableSet

private theorem inner_slab_ae_covered {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} (B : LocalBoxFrame U v z)
    (k : ℕ) :
    (volume : Measure (PParabolic.Space n × ℝ)).restrict
        (PParabolic.Analysis.Comparison.comparisonBox
          B.innerLo B.innerHi B.innerBottomTime B.innerTopTime) ≤
      (volume : Measure (PParabolic.Space n × ℝ)).restrict
        (selectedCellUnion B k) := by
  apply Measure.restrict_mono_ae
  filter_upwards [ae_away_from_dyadic_cuts B k] with y hcuts
  intro hy
  change y.1 ∈ PParabolic.Analysis.Comparison.spatialBox B.innerLo B.innerHi ∧
    y.2 ∈ Set.Ioo B.innerBottomTime B.innerTopTime at hy
  have hy' : y.1 ∈ PParabolic.Analysis.Comparison.spatialBox B.innerLo B.innerHi ∧
      y.2 ∈ Set.Ioo B.innerBottomTime B.innerTopTime := hy
  have hyOuter : y ∈ outerOpen B := by
    change y.1 ∈ PParabolic.Analysis.Comparison.spatialBox B.outerLo B.outerHi ∧
      y.2 ∈ Set.Ioo B.bottomTime B.topTime
    constructor
    · exact B.innerClosure_subset_outer (subset_closure hy'.1)
    · exact (inner_closed_time_subset_outer_open_time B
        ⟨hy'.2.1.le, hy'.2.2.le⟩)
  obtain ⟨i, hyCell⟩ := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.grid_cell_exists_away_from_cuts B k hyOuter hcuts
  have hi : i ∈ relevantCells B k := by
    simp only [relevantCells, Finset.mem_filter, Finset.mem_univ, true_and]
    intro hEmpty
    have hpoint : y.1 ∈ closure
        (dyadicCellDomain B k i) ∩
          closure (PParabolic.Analysis.Comparison.spatialBox B.innerLo B.innerHi) :=
      ⟨subset_closure hyCell.1, subset_closure hy'.1⟩
    rw [hEmpty] at hpoint
    exact hpoint
  exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi, by
    change y.1 ∈ dyadicCellDomain B k i ∧
      y.2 ∈ Set.Ioo B.innerBottomTime B.innerTopTime
    exact ⟨hyCell.1, hy'.2⟩⟩⟩

private theorem selected_cell_union_subset_enclosure {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} (B : LocalBoxFrame U v z)
    (k k₁ : ℕ) (_hk : k₁ ≤ k)
    {K : Set (PParabolic.Space n × ℝ)}
    (hcell : ∀ i : PParabolic.Analysis.DyadicCellIndex n k,
      (closure (dyadicCellDomain B k i) ∩
        closure (PParabolic.Analysis.Comparison.spatialBox B.innerLo B.innerHi) ≠ ∅) →
      closure (dyadicCellDomain B k i) ×ˢ
        Set.Icc B.innerBottomTime B.innerTopTime ⊆ K) :
    selectedCellUnion B k ⊆ K := by
  intro y hy
  change y ∈ ⋃ i ∈ relevantCells B k, cellSlab B k i at hy
  rcases Set.mem_iUnion.mp hy with ⟨i, hi⟩
  rcases Set.mem_iUnion.mp hi with ⟨hmem, hyCell⟩
  have hrel : closure (dyadicCellDomain B k i) ∩
      closure (PParabolic.Analysis.Comparison.spatialBox B.innerLo B.innerHi) ≠ ∅ := by
    simpa [relevantCells] using hmem
  have hcell' := hcell i hrel
  rcases hyCell with ⟨hyx, hyt⟩
  apply hcell'
  exact ⟨subset_closure hyx, hyt.1.le, hyt.2.le⟩

private theorem cutoff_compact_energy {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} {hn : 1 ≤ n} {p : PParabolic.Exponent}
    {B : LocalBoxFrame U v z}
    {hv : PParabolic.IsSuperparabolic p U (fun y => (v y : EReal))}
    (F : DyadicFillFamily hn p B hv)
    (vTilde : PParabolic.Space n × ℝ → ℝ)
    (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (η : ℝ) (k : ℕ) (K : Set (PParabolic.Space n × ℝ))
    (hK : IsCompact K) (hKO : K ⊆ outerOpen B)
    (hTilde : ContDiff ℝ (⊤ : ℕ∞) vTilde)
    (hG : PParabolic.IsWeakSupersolutionWith p (outerOpen B)
      (F.fill k) (G k))
    (hGint : Integrable (fun y => ‖G k y‖ ^ p.val) (volume.restrict K))
    (C_G : ℝ) (hGbound : (∫ y in K, ‖G k y‖ ^ p.val) ≤ C_G) :
    Integrable (fun y => ‖dyadicCutoff F vTilde η k y‖ ^ p.val)
        (volume.restrict K) ∧
      Integrable (fun y =>
        ‖PParabolic.HilbertVec.ofVec
          (dyadicCutoffGradient F vTilde G η k y)‖ ^ p.val)
        (volume.restrict K) ∧
      ∫ y in K,
        ‖PParabolic.HilbertVec.ofVec
          (dyadicCutoffGradient F vTilde G η k y)‖ ^ p.val ≤
        (2 : ℝ) ^ (p.val - 1) *
          ((∫ y in K,
            ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient vTilde y‖ ^ p.val) + C_G) := by
  have hTilde1 : ContDiff ℝ 1 vTilde := hTilde.of_le (by simp)
  have hgradCont :=
    PParabolic.Regularity.Internal.LocalEnergy.Power.continuousOn_testSpatialGradient
      isOpen_univ hTilde1.contDiffOn
  have hgradAesm : AEStronglyMeasurable
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient vTilde)
      (volume.restrict K) :=
    (hgradCont.mono (fun y _ => Set.mem_univ y)).aestronglyMeasurable
      hK.isClosed.measurableSet
  have hGmeasO : AEStronglyMeasurable (G k) (volume.restrict (outerOpen B)) :=
    hG.1.2.1
  have hGmeasK : AEStronglyMeasurable (G k) (volume.restrict K) :=
    hGmeasO.mono_measure (Measure.restrict_mono hKO le_rfl)
  have hGmem : MemLp (G k) p.q (volume.restrict K) := by
    apply (integrable_norm_rpow_iff hGmeasK p.q_ne_zero p.q_lt_top.ne).mp
    simpa only [p.q_toReal] using hGint
  have hgradInt : Integrable
      (fun y => ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient vTilde y‖ ^ p.val)
      (volume.restrict K) := by
    apply ContinuousOn.integrableOn_compact hK
    exact (Real.continuous_rpow_const p.pos.le).comp_continuousOn
      (hgradCont.mono (fun y _ => Set.mem_univ y)).norm
  have hgradMem : MemLp
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient vTilde)
      p.q (volume.restrict K) := by
    apply (integrable_norm_rpow_iff hgradAesm p.q_ne_zero p.q_lt_top.ne).mp
    simpa only [p.q_toReal] using hgradInt
  have hdiffAesm : AEStronglyMeasurable
      (fun y => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient vTilde y - G k y)
      (volume.restrict K) := hgradAesm.sub hGmeasK
  let raw : PParabolic.Space n × ℝ → ℝ := fun y => vTilde y - F.fill k y - η
  let positive : Set (PParabolic.Space n × ℝ) := {y | 0 < raw y}
  let diff : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
    PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient vTilde y - G k y
  let cutoffGrad : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
    PParabolic.HilbertVec.ofVec (dyadicCutoffGradient F vTilde G η k y)
  have hrawAesm : AEStronglyMeasurable raw (volume.restrict K) := by
    have htilde : AEStronglyMeasurable vTilde (volume.restrict K) :=
      hTilde.continuous.aestronglyMeasurable
    have hfill : AEStronglyMeasurable (F.fill k) (volume.restrict K) :=
      hG.1.1.mono_measure (Measure.restrict_mono hKO le_rfl)
    change AEStronglyMeasurable (fun y => vTilde y - F.fill k y - η)
      (volume.restrict K)
    exact (htilde.sub hfill).sub aestronglyMeasurable_const
  have hpositive : NullMeasurableSet positive (volume.restrict K) := by
    exact hrawAesm.aemeasurable.nullMeasurableSet_preimage isOpen_Ioi.measurableSet
  have hcutoffGradEq : cutoffGrad = positive.indicator diff := by
    funext y
    by_cases hy : y ∈ positive
    · have hpos : 0 < vTilde y - F.fill k y - η := by
        simpa [positive, raw] using hy
      have hηpos : η < vTilde y - F.fill k y := by linarith
      simp [cutoffGrad, Set.indicator_of_mem hy,
        dyadicCutoffGradient, hηpos, diff]
    · have hpos : ¬ 0 < vTilde y - F.fill k y - η := by
        simpa [positive, raw] using hy
      have hηpos : ¬ η < vTilde y - F.fill k y := by linarith
      simp [cutoffGrad, Set.indicator_of_notMem hy,
        dyadicCutoffGradient, hηpos]
  have hcutoffGradAesm : AEStronglyMeasurable cutoffGrad (volume.restrict K) := by
    rw [hcutoffGradEq]
    exact hdiffAesm.indicator₀ hpositive
  have hcutoffPowAesm : AEStronglyMeasurable (fun y => ‖cutoffGrad y‖ ^ p.val)
      (volume.restrict K) :=
    (Real.continuous_rpow_const p.pos.le).comp_aestronglyMeasurable hcutoffGradAesm.norm
  let coeff : ℝ := (2 : ℝ) ^ (p.val - 1)
  let smoothPow : PParabolic.Space n × ℝ → ℝ := fun y =>
    ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient vTilde y‖ ^ p.val
  let fillPow : PParabolic.Space n × ℝ → ℝ := fun y => ‖G k y‖ ^ p.val
  have hdomInt : Integrable (fun y => coeff * (smoothPow y + fillPow y))
      (volume.restrict K) := by
    dsimp [smoothPow, fillPow, coeff]
    exact (hgradInt.add hGint).const_mul ((2 : ℝ) ^ (p.val - 1))
  have hcutoffLe (y : PParabolic.Space n × ℝ) :
      ‖cutoffGrad y‖ ^ p.val ≤ coeff * (smoothPow y + fillPow y) := by
    have hnorm : ‖cutoffGrad y‖ ≤
        ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient vTilde y‖ + ‖G k y‖ := by
      rw [hcutoffGradEq]
      by_cases hy : y ∈ positive
      · have h := norm_sub_le
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient vTilde y) (G k y)
        simpa [Set.indicator_of_mem hy, diff] using h
      · simp [Set.indicator_of_notMem hy]
        positivity
    have hpow : (‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient vTilde y‖ +
        ‖G k y‖) ^ p.val ≤
        coeff * (‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient vTilde y‖ ^ p.val +
          ‖G k y‖ ^ p.val) := by
      have hNN := NNReal.rpow_add_le_mul_rpow_add_rpow
        ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient vTilde y‖₊
        ‖G k y‖₊ p.one_lt.le
      exact_mod_cast hNN
    calc
      ‖cutoffGrad y‖ ^ p.val ≤
          (‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient vTilde y‖ +
            ‖G k y‖) ^ p.val :=
        Real.rpow_le_rpow (norm_nonneg _) hnorm p.pos.le
      _ ≤ _ := by simpa [coeff, smoothPow, fillPow] using hpow
  have hcutoffLeNorm (y : PParabolic.Space n × ℝ) :
      ‖‖cutoffGrad y‖ ^ p.val‖ ≤ coeff * (smoothPow y + fillPow y) := by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact hcutoffLe y
  have hcutoffGradInt : Integrable (fun y => ‖cutoffGrad y‖ ^ p.val)
      (volume.restrict K) := hdomInt.mono' hcutoffPowAesm
        (Filter.Eventually.of_forall hcutoffLeNorm)
  have hcutoffGradBound :
      (∫ y in K, ‖cutoffGrad y‖ ^ p.val) ≤
        coeff * ((∫ y in K, smoothPow y) + (∫ y in K, fillPow y)) := by
    calc
      _ ≤ ∫ y in K, coeff * (smoothPow y + fillPow y) :=
        integral_mono_ae hcutoffGradInt hdomInt
          (Filter.Eventually.of_forall hcutoffLe)
      _ = coeff * ((∫ y in K, smoothPow y) + (∫ y in K, fillPow y)) := by
        rw [integral_const_mul, integral_add hgradInt hGint]
  have hGbound' : (∫ y in K, fillPow y) ≤ C_G := by
    simpa [fillPow] using hGbound
  have hcutoffGradBound' : (∫ y in K, ‖cutoffGrad y‖ ^ p.val) ≤
      coeff * ((∫ y in K, smoothPow y) + C_G) := by
    calc
      _ ≤ coeff * ((∫ y in K, smoothPow y) + (∫ y in K, fillPow y)) := hcutoffGradBound
      _ ≤ coeff * ((∫ y in K, smoothPow y) + C_G) := by
        apply mul_le_mul_of_nonneg_left _ (by dsimp [coeff]; positivity)
        linarith [hGbound']
  have hcutoffCont : ContinuousOn (dyadicCutoff F vTilde η k) K := by
    have hfillCont : ContinuousOn (F.fill k) K :=
      (F.continuous k).mono (hKO.trans subset_closure)
    have hrawCont : ContinuousOn (fun y => vTilde y - F.fill k y - η) K :=
      (hTilde.continuous.continuousOn.sub hfillCont).sub continuousOn_const
    have hpairCont : ContinuousOn (fun y => (vTilde y - F.fill k y - η, (0 : ℝ))) K :=
      hrawCont.prodMk continuousOn_const
    change ContinuousOn (fun y => max (vTilde y - F.fill k y - η) 0) K
    exact continuous_max.comp_continuousOn hpairCont
  have hcutoffValueInt : Integrable
      (fun y => ‖dyadicCutoff F vTilde η k y‖ ^ p.val)
      (volume.restrict K) := by
    apply ContinuousOn.integrableOn_compact hK
    exact (Real.continuous_rpow_const p.pos.le).comp_continuousOn
      hcutoffCont.norm
  refine ⟨?_, hcutoffGradInt, ?_⟩
  · simpa only [IntegrableOn] using hcutoffValueInt
  · simpa [cutoffGrad, coeff, smoothPow] using hcutoffGradBound'

private theorem grid_integral_bound {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} (B : LocalBoxFrame U v z)
    (k : ℕ) (K Q : Set (PParabolic.Space n × ℝ))
    (f g : PParabolic.Space n × ℝ → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (hCover : (volume : Measure (PParabolic.Space n × ℝ)).restrict Q ≤
      (volume : Measure (PParabolic.Space n × ℝ)).restrict
        (selectedCellUnion B k))
    (hUnionK : selectedCellUnion B k ⊆ K)
    (hCellK : ∀ i ∈ relevantCells B k, cellSlab B k i ⊆ K)
    (hPairwise : (↑(relevantCells B k) : Set
      (PParabolic.Analysis.DyadicCellIndex n k)).Pairwise
        (fun i j => Disjoint (cellSlab B k i) (cellSlab B k j)))
    (hfInt : Integrable f (volume.restrict K))
    (hgInt : Integrable g (volume.restrict K))
    (hfNonneg : ∀ y, 0 ≤ f y)
    (hgNonneg : ∀ y, 0 ≤ g y)
    (hCellBound : ∀ i ∈ relevantCells B k,
      (∫ y in cellSlab B k i, f y) ≤
        A * (∫ y in cellSlab B k i, g y)) :
    (∫ y in Q, f y) ≤ A * (∫ y in K, g y) := by
  let S := relevantCells B k
  let V := selectedCellUnion B k
  have hFIntV : Integrable f (volume.restrict V) :=
    hfInt.mono_measure (Measure.restrict_mono hUnionK le_rfl)
  have hGIntV : Integrable g (volume.restrict V) :=
    hgInt.mono_measure (Measure.restrict_mono hUnionK le_rfl)
  have hFCellInt : ∀ i ∈ S, IntegrableOn f (cellSlab B k i) volume := by
    intro i hi
    exact hfInt.mono_measure (Measure.restrict_mono (hCellK i hi) le_rfl)
  have hGCellInt : ∀ i ∈ S, IntegrableOn g (cellSlab B k i) volume := by
    intro i hi
    exact hgInt.mono_measure (Measure.restrict_mono (hCellK i hi) le_rfl)
  have hFsum : (∫ y in V, f y) =
      ∑ i ∈ S, (∫ y in cellSlab B k i, f y) :=
    integral_biUnion_finset S
      (fun i hi => cell_slabs_measurable B k i) hPairwise hFCellInt
  have hGsum : (∫ y in V, g y) =
      ∑ i ∈ S, (∫ y in cellSlab B k i, g y) :=
    integral_biUnion_finset S
      (fun i hi => cell_slabs_measurable B k i) hPairwise hGCellInt
  have hsumBound :
      (∑ i ∈ S, (∫ y in cellSlab B k i, f y)) ≤
        A * (∑ i ∈ S, (∫ y in cellSlab B k i, g y)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => hCellBound i hi
  have hVtoK : (volume : Measure (PParabolic.Space n × ℝ)).restrict V ≤
      (volume : Measure (PParabolic.Space n × ℝ)).restrict K :=
    Measure.restrict_mono hUnionK le_rfl
  have hGleK : (∫ y in V, g y) ≤ (∫ y in K, g y) :=
    integral_mono_measure hVtoK
      (Filter.Eventually.of_forall hgNonneg) hgInt
  calc
    _ ≤ ∫ y in V, f y := integral_mono_measure hCover
      (Filter.Eventually.of_forall hfNonneg) hFIntV
    _ = ∑ i ∈ S, (∫ y in cellSlab B k i, f y) := hFsum
    _ ≤ A * (∑ i ∈ S, (∫ y in cellSlab B k i, g y)) := hsumBound
    _ = A * (∫ y in V, g y) := by rw [hGsum]
    _ ≤ A * (∫ y in K, g y) := mul_le_mul_of_nonneg_left hGleK hA

private theorem affine_integral_cell_bound {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} {hn : 1 ≤ n} {p : PParabolic.Exponent}
    {B : LocalBoxFrame U v z}
    {hv : PParabolic.IsSuperparabolic p U (fun y => (v y : EReal))}
    (F : DyadicFillFamily hn p B hv)
    (vTilde : PParabolic.Space n × ℝ → ℝ)
    (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (η ℓ₀ : ℝ) (hℓ₀ : 0 < ℓ₀)
    (hside : ∀ j, B.outerHi j - B.outerLo j = ℓ₀)
    (C_A : ℝ)
    (hAffine : ∀ (c : PParabolic.Space n) {ℓ : ℝ} (_hℓ : 0 < ℓ)
      (a b : ℝ) (_hab : a < b) (f : PParabolic.Space n × ℝ → ℝ)
      (g : PParabolic.Space n × ℝ → PParabolic.Space n),
      (∀ᵐ t ∂volume.restrict (Set.Ioo a b),
        ∃ w : PParabolic.FunctionSpaces.W10pFunction
            (PParabolic.FunctionSpaces.affineCell c ℓ) p.q,
          w.toW1pFunction.toFun = (fun x => f (x, t)) ∧
          w.toW1pFunction.grad = (fun x => g (x, t))) →
      Integrable (fun t => ∫ x, ‖f (x, t)‖ ^ p.val
        ∂volume.restrict (PParabolic.FunctionSpaces.affineCell c ℓ))
        (volume.restrict (Set.Ioo a b)) →
      Integrable (fun t => ∫ x,
        ‖PParabolic.HilbertVec.ofVec (g (x, t))‖ ^ p.val
          ∂volume.restrict (PParabolic.FunctionSpaces.affineCell c ℓ))
        (volume.restrict (Set.Ioo a b)) →
      ∫ t, (∫ x, ‖f (x, t)‖ ^ p.val
        ∂volume.restrict (PParabolic.FunctionSpaces.affineCell c ℓ))
        ∂volume.restrict (Set.Ioo a b) ≤
      C_A * ℓ ^ p.val * ∫ t, (∫ x,
        ‖PParabolic.HilbertVec.ofVec (g (x, t))‖ ^ p.val
          ∂volume.restrict (PParabolic.FunctionSpaces.affineCell c ℓ))
        ∂volume.restrict (Set.Ioo a b))
    (K : Set (PParabolic.Space n × ℝ))
    (k : ℕ) (i : PParabolic.Analysis.DyadicCellIndex n k)
    (hCellK : cellSlab B k i ⊆ K)
    (hValueInt : Integrable
      (fun y => ‖dyadicCutoff F vTilde η k y‖ ^ p.val)
      (volume.restrict K))
    (hGradInt : Integrable (fun y => ‖PParabolic.HilbertVec.ofVec
      (dyadicCutoffGradient F vTilde G η k y)‖ ^ p.val)
      (volume.restrict K))
    (hSlices : ∀ᵐ t ∂volume.restrict (Set.Ioo B.innerBottomTime B.innerTopTime),
      ∃ w : PParabolic.FunctionSpaces.W10pFunction
          (dyadicCellDomain B k i) p.q,
        (w.toW1pFunction.toFun =ᵐ[volume.restrict
            (dyadicCellDomain B k i)]
          (fun x => dyadicCutoff F vTilde η k (x, t))) ∧
        (∀ j, (fun x => w.toW1pFunction.grad x j) =ᵐ[volume.restrict
            (dyadicCellDomain B k i)]
          (fun x => dyadicCutoffGradient F vTilde G η k (x, t) j))) :
    (∫ y in cellSlab B k i,
      ‖dyadicCutoff F vTilde η k y‖ ^ p.val) ≤
      C_A * (ℓ₀ / ((2 ^ k : ℕ) : ℝ)) ^ p.val *
        (∫ y in cellSlab B k i,
          ‖PParabolic.HilbertVec.ofVec
            (dyadicCutoffGradient F vTilde G η k y)‖ ^ p.val) := by
  let D := dyadicCellDomain B k i
  let a := B.innerBottomTime
  let b := B.innerTopTime
  let ell := ℓ₀ / ((2 ^ k : ℕ) : ℝ)
  have hell : 0 < ell := div_pos hℓ₀ (by positivity)
  have hCellEq := dyadic_cell_eq_affine B k i hℓ₀ hside
  have hSlicesExact := exact_cell_slices k i hCellEq hSlices
  let valuePow : PParabolic.Space n × ℝ → ℝ := fun y =>
    ‖dyadicCutoff F vTilde η k y‖ ^ p.val
  let gradPow : PParabolic.Space n × ℝ → ℝ := fun y =>
    ‖PParabolic.HilbertVec.ofVec
      (dyadicCutoffGradient F vTilde G η k y)‖ ^ p.val
  have hprod : (volume : Measure (PParabolic.Space n × ℝ)).restrict
      (cellSlab B k i) =
      (volume.restrict D).prod (volume.restrict (Set.Ioo a b)) := by
    rw [cellSlab, PParabolic.spaceTimeCylinder,
      Measure.volume_eq_prod (PParabolic.Space n) ℝ, Measure.prod_restrict]
  have hvalueCellInt : Integrable valuePow
      ((volume.restrict D).prod (volume.restrict (Set.Ioo a b))) := by
    have h := hValueInt.mono_measure (Measure.restrict_mono hCellK le_rfl)
    rw [← hprod]
    simpa only [valuePow] using h
  have hgradCellInt : Integrable gradPow
      ((volume.restrict D).prod (volume.restrict (Set.Ioo a b))) := by
    have h := hGradInt.mono_measure (Measure.restrict_mono hCellK le_rfl)
    rw [← hprod]
    simpa only [gradPow] using h
  have hvalueTimeInt : Integrable
      (fun t => ∫ x, ‖dyadicCutoff F vTilde η k (x, t)‖ ^ p.val
        ∂volume.restrict D) (volume.restrict (Set.Ioo a b)) := by
    simpa [valuePow, D] using hvalueCellInt.integral_prod_right
  have hgradTimeInt : Integrable
      (fun t => ∫ x,
        ‖PParabolic.HilbertVec.ofVec
          (dyadicCutoffGradient F vTilde G η k (x, t))‖ ^ p.val
          ∂volume.restrict D) (volume.restrict (Set.Ioo a b)) := by
    simpa [gradPow, D] using hgradCellInt.integral_prod_right
  have hvalueTimeIntAffine : Integrable
      (fun t => ∫ x, ‖dyadicCutoff F vTilde η k (x, t)‖ ^ p.val
        ∂volume.restrict
          (PParabolic.FunctionSpaces.affineCell
            (dyadicCellLo B k i) ell))
      (volume.restrict (Set.Ioo a b)) := by
    simpa [D, hCellEq, ell] using hvalueTimeInt
  have hgradTimeIntAffine : Integrable
      (fun t => ∫ x,
        ‖PParabolic.HilbertVec.ofVec
          (dyadicCutoffGradient F vTilde G η k (x, t))‖ ^ p.val
          ∂volume.restrict
            (PParabolic.FunctionSpaces.affineCell
              (dyadicCellLo B k i) ell))
      (volume.restrict (Set.Ioo a b)) := by
    simpa [D, hCellEq, ell] using hgradTimeInt
  have hAffineBound := hAffine
    (dyadicCellLo B k i) hell a b B.innerTimePositive
    (fun y => dyadicCutoff F vTilde η k y)
    (fun y => dyadicCutoffGradient F vTilde G η k y)
    hSlicesExact hvalueTimeIntAffine hgradTimeIntAffine
  have hvalueIter : (∫ y in cellSlab B k i, valuePow y) =
      ∫ t, (∫ x, ‖dyadicCutoff F vTilde η k (x, t)‖ ^ p.val
        ∂volume.restrict D) ∂volume.restrict (Set.Ioo a b) := by
    rw [hprod]
    exact integral_prod_symm valuePow hvalueCellInt
  have hgradIter : (∫ y in cellSlab B k i, gradPow y) =
      ∫ t, (∫ x,
        ‖PParabolic.HilbertVec.ofVec
          (dyadicCutoffGradient F vTilde G η k (x, t))‖ ^ p.val
          ∂volume.restrict D) ∂volume.restrict (Set.Ioo a b) := by
    rw [hprod]
    exact integral_prod_symm gradPow hgradCellInt
  calc
    _ = ∫ t, (∫ x,
        ‖dyadicCutoff F vTilde η k (x, t)‖ ^ p.val
          ∂volume.restrict D) ∂volume.restrict (Set.Ioo a b) := by
      simpa only [valuePow, D, a, b] using hvalueIter
    _ ≤ C_A * ell ^ p.val * ∫ t, (∫ x,
        ‖PParabolic.HilbertVec.ofVec
          (dyadicCutoffGradient F vTilde G η k (x, t))‖ ^ p.val
          ∂volume.restrict D) ∂volume.restrict (Set.Ioo a b) := by
      simpa [D, hCellEq, ell] using hAffineBound
    _ = C_A * ell ^ p.val * (∫ y in cellSlab B k i, gradPow y) := by
      rw [hgradIter]



/-- A fixed compact enclosure for every sufficiently fine cell meeting the inner box.
The constants and enclosure are selected before the level `k`.-/
private theorem compact_cell_enclosure {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} (B : LocalBoxFrame U v z) :
    ∃ ℓ₀ : ℝ, 0 < ℓ₀ ∧
      (∀ j, B.outerHi j - B.outerLo j = ℓ₀) ∧
      ∃ K : Set (PParabolic.Space n × ℝ), IsCompact K ∧
        K ⊆ outerOpen B ∧
        ∃ k₁ : ℕ, ∀ k, k₁ ≤ k →
          ∀ i : PParabolic.Analysis.DyadicCellIndex n k,
            (closure (dyadicCellDomain B k i) ∩
              closure (PParabolic.Analysis.Comparison.spatialBox B.innerLo B.innerHi) ≠ ∅) →
            closure (dyadicCellDomain B k i) ×ˢ
                Set.Icc B.innerBottomTime B.innerTopTime ⊆ K := by
  obtain ⟨ℓ₀, hℓ₀, hside⟩ := B.outer_isCube
  let inner := PParabolic.Analysis.Comparison.spatialBox B.innerLo B.innerHi
  let outer := PParabolic.Analysis.Comparison.spatialBox B.outerLo B.outerHi
  let midLo : PParabolic.Space n := fun i => (B.outerLo i + B.innerLo i) / 2
  let midHi : PParabolic.Space n := fun i => (B.innerHi i + B.outerHi i) / 2
  have hinnerWidth : ∀ i, B.innerLo i < B.innerHi i := B.innerPositiveWidth
  have hendpointLo i : B.outerLo i < B.innerLo i := by
    have hmem := B.innerClosure_subset_outer
      (inner_lower_endpoint_mem_closure B.innerLo B.innerHi hinnerWidth i)
    simpa [innerLowerEndpoint] using (hmem i).1
  have hendpointHi i : B.innerHi i < B.outerHi i := by
    have hmem := B.innerClosure_subset_outer
      (inner_upper_endpoint_mem_closure B.innerLo B.innerHi hinnerWidth i)
    simpa [innerUpperEndpoint] using (hmem i).2
  have hmidLoLower i : B.outerLo i < midLo i := by
    dsimp [midLo]
    linarith [hendpointLo i]
  have hmidLoUpper i : midLo i < B.innerLo i := by
    dsimp [midLo]
    linarith [hendpointLo i]
  have hmidHiLower i : B.innerHi i < midHi i := by
    dsimp [midHi]
    linarith [hendpointHi i]
  have hmidHiUpper i : midHi i < B.outerHi i := by
    dsimp [midHi]
    linarith [hendpointHi i]
  have hinnerMid : closure inner ⊆
      PParabolic.Analysis.Comparison.spatialBox midLo midHi := by
    intro x hx i
    have hcoord := PParabolic.Analysis.Comparison.coordinate_bounds_of_mem_closure_spatialBox B.innerLo B.innerHi i hx
    exact ⟨lt_of_lt_of_le (hmidLoUpper i) hcoord.1,
      lt_of_le_of_lt hcoord.2 (hmidHiLower i)⟩
  have hmidOuter : closure
      (PParabolic.Analysis.Comparison.spatialBox midLo midHi) ⊆ outer := by
    intro x hx i
    have hcoord := PParabolic.Analysis.Comparison.coordinate_bounds_of_mem_closure_spatialBox midLo midHi i hx
    exact ⟨lt_of_lt_of_le (hmidLoLower i) hcoord.1,
      lt_of_le_of_lt hcoord.2 (hmidHiUpper i)⟩
  let innerClosure := closure inner
  have hInnerCompact : IsCompact innerClosure :=
    PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact
      B.innerLo B.innerHi
  have hmidOpen : IsOpen (PParabolic.Analysis.Comparison.spatialBox midLo midHi) :=
    PParabolic.Equation.Internal.Comparison.spatialBox_isOpen midLo midHi
  obtain ⟨δ, hδ, hδinner⟩ := hInnerCompact.exists_cthickening_subset_open hmidOpen hinnerMid
  have hpow : Tendsto (fun k : ℕ => (2 : ℝ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hev : ∀ᶠ k in atTop, ℓ₀ / δ < (2 : ℝ) ^ k :=
    hpow.eventually_gt_atTop (ℓ₀ / δ)
  obtain ⟨k₁, hk₁⟩ := Filter.eventually_atTop.1 hev
  let Kspace := closure (PParabolic.Analysis.Comparison.spatialBox midLo midHi)
  let K := Kspace ×ˢ Set.Icc B.innerBottomTime B.innerTopTime
  have hKspacecompact : IsCompact Kspace :=
    PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact midLo midHi
  have hKcompact : IsCompact K := hKspacecompact.prod isCompact_Icc
  have hKsubset : K ⊆ outerOpen B := by
    intro y hy
    rcases hy with ⟨hyx, hyt⟩
    have htime := inner_closed_time_subset_outer_open_time B hyt
    rw [outerOpen, PParabolic.Analysis.Comparison.comparisonBox]
    exact ⟨hmidOuter hyx, htime.1, htime.2⟩
  refine ⟨ℓ₀, hℓ₀, hside, K, hKcompact, hKsubset, k₁, ?_⟩
  intro k hk i hmeet
  have hpowk : ℓ₀ / δ < ((2 ^ k : ℕ) : ℝ) := by
    have hpowk := hk₁ k hk
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hpowk
  have hden : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  have hwidth : ℓ₀ / ((2 ^ k : ℕ) : ℝ) < δ := by
    apply (div_lt_iff₀ hden).2
    have hm := (div_lt_iff₀ hδ).mp hpowk
    nlinarith
  rcases Set.nonempty_iff_ne_empty.mpr hmeet with ⟨y, hyCell, hyInner⟩
  have hclose : ∀ x ∈ closure (dyadicCellDomain B k i),
      dist x y ≤ ℓ₀ / ((2 ^ k : ℕ) : ℝ) := by
    intro x hx
    rw [dist_eq_norm]
    apply (pi_norm_le_iff_of_nonneg (div_nonneg hℓ₀.le (Nat.cast_nonneg _))).2
    intro j
    have hxj := PParabolic.Analysis.Comparison.coordinate_bounds_of_mem_closure_spatialBox
      (dyadicCellLo B k i)
      (dyadicCellHi B k i) j hx
    have hyj := PParabolic.Analysis.Comparison.coordinate_bounds_of_mem_closure_spatialBox
      (dyadicCellLo B k i)
      (dyadicCellHi B k i) j hyCell
    rw [Real.norm_eq_abs, Pi.sub_apply, abs_le]
    have hjwidth := dyadic_cell_width B k i j
    rw [hside j] at hjwidth
    constructor <;> linarith
  have hcellMid : closure (dyadicCellDomain B k i) ⊆
      PParabolic.Analysis.Comparison.spatialBox midLo midHi := by
    intro x hx
    have hthick : x ∈ Metric.cthickening δ innerClosure :=
      Metric.mem_cthickening_of_dist_le x y δ innerClosure hyInner
        (le_of_lt ((hclose x hx).trans_lt hwidth))
    exact hδinner hthick
  intro y' hy'
  rcases hy' with ⟨hyx, hyt⟩
  exact ⟨subset_closure (hcellMid hyx), hyt⟩

private theorem uniform_fill_energy {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} {hn : 1 ≤ n} {p : PParabolic.Exponent}
    {B : LocalBoxFrame U v z}
    {hv : PParabolic.IsSuperparabolic p U (fun y => (v y : EReal))}
    (F : DyadicFillFamily hn p B hv)
    (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG : ∀ k, PParabolic.IsWeakSupersolutionWith p
      (outerOpen B) (F.fill k) (G k)) :
    ∃ ℓ₀ : ℝ, 0 < ℓ₀ ∧
      (∀ j, B.outerHi j - B.outerLo j = ℓ₀) ∧
      ∃ K : Set (PParabolic.Space n × ℝ), IsCompact K ∧
        K ⊆ outerOpen B ∧
      ∃ k₁ : ℕ,
        (∀ k, k₁ ≤ k →
          ∀ i : PParabolic.Analysis.DyadicCellIndex n k,
            (closure (dyadicCellDomain B k i) ∩
              closure (PParabolic.Analysis.Comparison.spatialBox B.innerLo B.innerHi) ≠ ∅) →
            closure (dyadicCellDomain B k i) ×ˢ
                Set.Icc B.innerBottomTime B.innerTopTime ⊆ K) ∧
        ∃ C : ℝ, 0 ≤ C ∧
          ∀ k,
            Integrable (fun y => ‖G k y‖ ^ p.val) (volume.restrict K) ∧
              (∫ y in K, ‖G k y‖ ^ p.val) ≤ C := by
  obtain ⟨ℓ₀, hℓ₀, hside, K, hK, hKO, k₁, hcell⟩ := compact_cell_enclosure B
  let O := outerOpen B
  have hO : IsOpen O := outerOpen_isOpen B
  let M := B.upperBound - B.lowerBound
  obtain ⟨C, hC, henergy⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_bounded_gradient_power_compact
      p O hO M K hK hKO
  obtain ⟨_, _, _, _, _, _, hshift, _, _, _, _, _⟩ :=
    PParabolic.Equation.weak_equation_locality.{0, 0, 0}
  have hcarrier : outerOpen B =
      PParabolic.spaceTimeCylinder
        (PParabolic.Analysis.Comparison.spatialBox B.outerLo B.outerHi)
        B.bottomTime B.topTime := by
    ext ⟨x, t⟩
    simp [outerOpen, PParabolic.Analysis.Comparison.comparisonBox,
      PParabolic.Analysis.Comparison.spatialBox, PParabolic.spaceTimeCylinder]
  refine ⟨ℓ₀, hℓ₀, hside, K, hK, hKO, k₁, hcell, C, hC, ?_⟩
  intro k
  have hGk : PParabolic.IsWeakSupersolutionWith p
      (PParabolic.spaceTimeCylinder
        (PParabolic.Analysis.Comparison.spatialBox B.outerLo B.outerHi)
        B.bottomTime B.topTime) (F.fill k) (G k) := by
    simpa only [hcarrier] using hG k
  have hweak' : PParabolic.IsWeakSupersolutionWith p
      (PParabolic.spaceTimeCylinder
        (PParabolic.Analysis.Comparison.spatialBox B.outerLo B.outerHi)
        B.bottomTime B.topTime)
      (fun y => F.fill k y + -B.lowerBound) (G k) :=
    hshift (-B.lowerBound) hGk
  have hweak : PParabolic.IsWeakSupersolutionWith p O
      (fun y => F.fill k y + -B.lowerBound) (G k) := by
    simpa only [hcarrier, O] using hweak'
  have hbounded : ∀ᵐ y ∂volume.restrict O,
      0 ≤ F.fill k y + -B.lowerBound ∧ F.fill k y + -B.lowerBound ≤ M := by
    filter_upwards [ae_restrict_mem hO.measurableSet] with y hy
    have hyClosed : y ∈ outerClosed B := subset_closure hy
    have hlow := F.lower_bound k y hyClosed
    have hupp := F.upper_bound k y hyClosed
    constructor
    · change 0 ≤ F.fill k y - B.lowerBound
      linarith
    · change F.fill k y - B.lowerBound ≤ B.upperBound - B.lowerBound
      linarith
  obtain ⟨hint, hbound⟩ := henergy
    (fun y => F.fill k y + -B.lowerBound) (G k) hweak hbounded
  exact ⟨hint, hbound⟩

/-- A common local energy bound is available for all dyadic fills on the
inner cylinder.
-/
private theorem dyadic_bound {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (B : LocalBoxFrame U v z)
    (hU : IsOpen U) (hvcont : ContinuousOn v U)
    (hv : PParabolic.IsSuperparabolic p U (fun y => (v y : EReal)))
    {η : ℝ} (hη : 0 < η) :
    let F := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.dyadicFillFamily hn p B hvcont hv
    ∃ (vTilde : PParabolic.Space n × ℝ → ℝ) (L : Set (PParabolic.Space n × ℝ))
      (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
      (k₀ : ℕ) (ℓ₀ : ℝ) (K : Set (PParabolic.Space n × ℝ)) (k₁ : ℕ) (C : ℝ),
      ContDiff ℝ (⊤ : ℕ∞) vTilde ∧ HasCompactSupport vTilde ∧ IsCompact L ∧
      tsupport vTilde ⊆ L ∧
      (∀ y ∈ outerClosed B, |vTilde y - v y| < η / 2) ∧
      (∀ k, PParabolic.IsWeakSupersolutionWith p (outerOpen B)
        (F.fill k) (G k)) ∧
      (∀ k, k₀ ≤ k → ∀ i : PParabolic.Analysis.DyadicCellIndex n k,
        (closure (dyadicCellDomain B k i) ∩
          closure (PParabolic.Analysis.Comparison.spatialBox B.innerLo B.innerHi) ≠ ∅) →
        ∀ᵐ t ∂volume.restrict (Set.Ioo B.innerBottomTime B.innerTopTime),
          ∃ w : PParabolic.FunctionSpaces.W10pFunction
              (dyadicCellDomain B k i) p.q,
            (w.toW1pFunction.toFun =ᵐ[volume.restrict
                (dyadicCellDomain B k i)]
              (fun x => dyadicCutoff F vTilde η k (x, t))) ∧
            (∀ j, (fun x => w.toW1pFunction.grad x j) =ᵐ[volume.restrict
                (dyadicCellDomain B k i)]
              (fun x => dyadicCutoffGradient F vTilde G η k (x, t) j)) ∧
            (∀ᵐ x ∂volume.restrict
                (dyadicCellDomain B k i),
              ‖PParabolic.HilbertVec.ofVec (w.toW1pFunction.grad x)‖ ≤
                ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient vTilde (x, t)‖ +
                ‖G k (x, t)‖)) ∧
      0 < ℓ₀ ∧ (∀ j, B.outerHi j - B.outerLo j = ℓ₀) ∧
      IsCompact K ∧ K ⊆ outerOpen B ∧
      (∀ k, k₁ ≤ k →
        ∀ i : PParabolic.Analysis.DyadicCellIndex n k,
          (closure (dyadicCellDomain B k i) ∩
            closure (PParabolic.Analysis.Comparison.spatialBox B.innerLo B.innerHi) ≠ ∅) →
          closure (dyadicCellDomain B k i) ×ˢ
            Set.Icc B.innerBottomTime B.innerTopTime ⊆ K) ∧
      0 ≤ C ∧
      ∀ k, Nat.max k₀ k₁ ≤ k →
        (∫ y in PParabolic.Analysis.Comparison.comparisonBox
            B.innerLo B.innerHi B.innerBottomTime B.innerTopTime,
          (dyadicCutoff F vTilde η k y) ^ p.val) ≤
          C * (ℓ₀ / ((2 ^ k : ℕ) : ℝ)) ^ p.val := by
  dsimp only
  let F := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.dyadicFillFamily hn p B hvcont hv
  obtain ⟨vTilde, L, G, k₀, hTilde, hTildeCompact, hL, hsupport,
    hApprox, hG, hSlices⟩ :=
    PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.dyadic_fill_cutoff_difference_has_zero_trace hn p B hU hvcont hv hη
  obtain ⟨ℓ₀, hℓ₀, hside, K, hK, hKO, k₁, hCellEnclosure, C_G, hC_G,
    hUniformEnergy⟩ := uniform_fill_energy F G hG
  obtain ⟨C_A, hC_A, _, _, hAffine⟩ :=
    PParabolic.FunctionSpaces.exists_affine_cell_poincare_constant hn p
  let smoothGrad := PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient vTilde
  have hTilde1 : ContDiff ℝ 1 vTilde := hTilde.of_le (by simp)
  have hGradCont :=
    PParabolic.Regularity.Internal.LocalEnergy.Power.continuousOn_testSpatialGradient
      isOpen_univ hTilde1.contDiffOn
  have hSmoothPowerInt : Integrable (fun y => ‖smoothGrad y‖ ^ p.val)
      (volume.restrict K) := by
    apply ContinuousOn.integrableOn_compact hK
    exact (Real.continuous_rpow_const p.pos.le).comp_continuousOn
      (hGradCont.mono (fun y _ => Set.mem_univ y)).norm
  let E_tilde : ℝ := ∫ y in K, ‖smoothGrad y‖ ^ p.val
  have hE_tilde : 0 ≤ E_tilde := by
    dsimp [E_tilde]
    exact integral_nonneg fun y => Real.rpow_nonneg (norm_nonneg _) _
  let coeff : ℝ := (2 : ℝ) ^ (p.val - 1)
  have hcoeff : 0 ≤ coeff := by dsimp [coeff]; positivity
  let C : ℝ := C_A * coeff * (E_tilde + C_G)
  have hC : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (mul_nonneg hC_A hcoeff) (add_nonneg hE_tilde hC_G)
  have hRate : ∀ k, Nat.max k₀ k₁ ≤ k →
      (∫ y in PParabolic.Analysis.Comparison.comparisonBox
          B.innerLo B.innerHi B.innerBottomTime B.innerTopTime,
        (dyadicCutoff F vTilde η k y) ^ p.val) ≤
        C * (ℓ₀ / ((2 ^ k : ℕ) : ℝ)) ^ p.val := by
    intro k hk
    have hk₀ : k₀ ≤ k := (Nat.le_max_left _ _).trans hk
    have hk₁ : k₁ ≤ k := (Nat.le_max_right _ _).trans hk
    obtain ⟨hGint, hGbound⟩ := hUniformEnergy k
    obtain ⟨hValueInt, hGradInt, hGradBound⟩ :=
      cutoff_compact_energy F vTilde G η k K hK hKO hTilde (hG k)
        hGint C_G hGbound
    have hGradBound' :
        (∫ y in K, ‖PParabolic.HilbertVec.ofVec
          (dyadicCutoffGradient F vTilde G η k y)‖ ^ p.val) ≤
        coeff * (E_tilde + C_G) := by
      simpa [E_tilde, coeff, smoothGrad] using hGradBound
    let A : ℝ := C_A * (ℓ₀ / ((2 ^ k : ℕ) : ℝ)) ^ p.val
    have hA : 0 ≤ A := by
      dsimp [A]
      exact mul_nonneg hC_A (Real.rpow_nonneg (div_nonneg hℓ₀.le (by positivity)) _)
    have hUnionK := selected_cell_union_subset_enclosure B k k₁ hk₁
      (hCellEnclosure k hk₁)
    have hCellK : ∀ i ∈ relevantCells B k,
        cellSlab B k i ⊆ K := by
      intro i hi y hy
      apply hUnionK
      exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi, hy⟩⟩
    have hCellBound : ∀ i ∈ relevantCells B k,
        (∫ y in cellSlab B k i,
          ‖dyadicCutoff F vTilde η k y‖ ^ p.val) ≤
        A * (∫ y in cellSlab B k i,
          ‖PParabolic.HilbertVec.ofVec
            (dyadicCutoffGradient F vTilde G η k y)‖ ^ p.val) := by
      intro i hi
      have hrel :
          (closure (dyadicCellDomain B k i) ∩
            closure (PParabolic.Analysis.Comparison.spatialBox B.innerLo B.innerHi) ≠ ∅) := by
        simpa [relevantCells] using hi
      have hSlicesFull := hSlices k hk₀ i hrel
      have hSlicesValueGradient :
          ∀ᵐ t ∂volume.restrict (Set.Ioo B.innerBottomTime B.innerTopTime),
            ∃ w : PParabolic.FunctionSpaces.W10pFunction
                (dyadicCellDomain B k i) p.q,
              (w.toW1pFunction.toFun =ᵐ[volume.restrict
                  (dyadicCellDomain B k i)]
                (fun x => dyadicCutoff F vTilde η k (x, t))) ∧
              (∀ j, (fun x => w.toW1pFunction.grad x j) =ᵐ[volume.restrict
                  (dyadicCellDomain B k i)]
                (fun x => dyadicCutoffGradient F vTilde G η k (x, t) j)) :=
        by
          filter_upwards [hSlicesFull] with t h
          rcases h with ⟨w, hvalue, hgradient, _hdom⟩
          exact ⟨w, hvalue, hgradient⟩
      have hCellSlabK : cellSlab B k i ⊆ K := hCellK i hi
      have hCellAffineBound := affine_integral_cell_bound F vTilde G η ℓ₀
        hℓ₀ hside C_A hAffine K k i hCellSlabK
        hValueInt hGradInt hSlicesValueGradient
      simpa [A] using hCellAffineBound
    have hGrid := grid_integral_bound B k K
      (PParabolic.Analysis.Comparison.comparisonBox
        B.innerLo B.innerHi B.innerBottomTime B.innerTopTime)
      (fun y => ‖dyadicCutoff F vTilde η k y‖ ^ p.val)
      (fun y => ‖PParabolic.HilbertVec.ofVec
        (dyadicCutoffGradient F vTilde G η k y)‖ ^ p.val)
      A hA (inner_slab_ae_covered B k) hUnionK hCellK
      (cell_slabs_pairwise_disjoint B k) hValueInt hGradInt
      (fun y => Real.rpow_nonneg (norm_nonneg _) _)
      (fun y => Real.rpow_nonneg (norm_nonneg _) _) hCellBound
    have hnormEq :
        (∫ y in PParabolic.Analysis.Comparison.comparisonBox
            B.innerLo B.innerHi B.innerBottomTime B.innerTopTime,
          (dyadicCutoff F vTilde η k y) ^ p.val) =
        (∫ y in PParabolic.Analysis.Comparison.comparisonBox
            B.innerLo B.innerHi B.innerBottomTime B.innerTopTime,
          ‖dyadicCutoff F vTilde η k y‖ ^ p.val) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y => by
        have hnonneg : 0 ≤ dyadicCutoff F vTilde η k y := by
          simp [dyadicCutoff]
        change dyadicCutoff F vTilde η k y ^ p.val =
          ‖dyadicCutoff F vTilde η k y‖ ^ p.val
        rw [Real.norm_of_nonneg hnonneg]
    calc
      _ = ∫ y in PParabolic.Analysis.Comparison.comparisonBox
            B.innerLo B.innerHi B.innerBottomTime B.innerTopTime,
          ‖dyadicCutoff F vTilde η k y‖ ^ p.val := hnormEq
      _ ≤ A * (∫ y in K, ‖PParabolic.HilbertVec.ofVec
            (dyadicCutoffGradient F vTilde G η k y)‖ ^ p.val) := hGrid
      _ ≤ A * (coeff * (E_tilde + C_G)) := mul_le_mul_of_nonneg_left hGradBound' hA
      _ = C * (ℓ₀ / ((2 ^ k : ℕ) : ℝ)) ^ p.val := by
        dsimp [A, C]
        ring
  refine ⟨vTilde, L, G, k₀, ℓ₀, K, k₁, C, ?_⟩
  refine ⟨hTilde, hTildeCompact, hL, hsupport, hApprox, hG, hSlices,
    hℓ₀, hside, hK, hKO, hCellEnclosure, hC, hRate⟩


/-- choose the same
smooth approximation and already-glued gradient family as the zero-trace
lemma, and prove the level-uniform integrated shrinking estimate.-/
theorem dyadic_fill_local_energy_and_convergence {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (B : LocalBoxFrame U v z)
    (hU : IsOpen U) (hvcont : ContinuousOn v U)
    (hv : PParabolic.IsSuperparabolic p U (fun y => (v y : EReal)))
    {η : ℝ} (hη : 0 < η) :
    let F := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.dyadicFillFamily hn p B hvcont hv
    ∃ (vTilde : PParabolic.Space n × ℝ → ℝ) (L : Set (PParabolic.Space n × ℝ))
      (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
      (k₀ : ℕ) (ℓ₀ : ℝ) (K : Set (PParabolic.Space n × ℝ)) (k₁ : ℕ) (C : ℝ),
      ContDiff ℝ (⊤ : ℕ∞) vTilde ∧ HasCompactSupport vTilde ∧ IsCompact L ∧
      tsupport vTilde ⊆ L ∧
      (∀ y ∈ outerClosed B, |vTilde y - v y| < η / 2) ∧
      (∀ k, PParabolic.IsWeakSupersolutionWith p (outerOpen B)
        (F.fill k) (G k)) ∧
      (∀ k, k₀ ≤ k → ∀ i : PParabolic.Analysis.DyadicCellIndex n k,
        (closure (dyadicCellDomain B k i) ∩
          closure (PParabolic.Analysis.Comparison.spatialBox B.innerLo B.innerHi) ≠ ∅) →
        ∀ᵐ t ∂volume.restrict (Set.Ioo B.innerBottomTime B.innerTopTime),
          ∃ w : PParabolic.FunctionSpaces.W10pFunction
              (dyadicCellDomain B k i) p.q,
            (w.toW1pFunction.toFun =ᵐ[volume.restrict
                (dyadicCellDomain B k i)]
              (fun x => dyadicCutoff F vTilde η k (x, t))) ∧
            (∀ j, (fun x => w.toW1pFunction.grad x j) =ᵐ[volume.restrict
                (dyadicCellDomain B k i)]
              (fun x => dyadicCutoffGradient F vTilde G η k (x, t) j)) ∧
            (∀ᵐ x ∂volume.restrict
                (dyadicCellDomain B k i),
              ‖PParabolic.HilbertVec.ofVec (w.toW1pFunction.grad x)‖ ≤
                ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient vTilde (x, t)‖ +
                ‖G k (x, t)‖)) ∧
      0 < ℓ₀ ∧ (∀ j, B.outerHi j - B.outerLo j = ℓ₀) ∧
      IsCompact K ∧ K ⊆ outerOpen B ∧
      (∀ k, k₁ ≤ k →
        ∀ i : PParabolic.Analysis.DyadicCellIndex n k,
          (closure (dyadicCellDomain B k i) ∩
            closure (PParabolic.Analysis.Comparison.spatialBox B.innerLo B.innerHi) ≠ ∅) →
          closure (dyadicCellDomain B k i) ×ˢ
            Set.Icc B.innerBottomTime B.innerTopTime ⊆ K) ∧
      0 ≤ C ∧
      ∀ k, Nat.max k₀ k₁ ≤ k →
        (∫ y in PParabolic.Analysis.Comparison.comparisonBox
            B.innerLo B.innerHi B.innerBottomTime B.innerTopTime,
          (dyadicCutoff F vTilde η k y) ^ p.val) ≤
          C * (ℓ₀ / ((2 ^ k : ℕ) : ℝ)) ^ p.val := by
  exact dyadic_bound hn p B hU hvcont hv hη

end PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded
