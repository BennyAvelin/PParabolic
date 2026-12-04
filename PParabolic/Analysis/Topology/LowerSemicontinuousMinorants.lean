/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.Analysis.Geometry.SpaceTimeSumMetric
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! Reusable metric infima and lower-semicontinuous approximation on spacetime. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Set Filter
open scoped Topology

namespace PParabolic.Analysis

universe u

private def metricInfimumGenericKernel {X : Type u} [MetricSpace X]
    (q : X → EReal) (j : ℕ) (z w : X) : ℝ :=
  (min (q w) ((j + 1 : ℕ) : EReal)).toReal +
    ((j + 1 : ℕ) : ℝ) * dist z w

private def metricInfimumGenericG {X : Type u} [MetricSpace X]
    (q : X → EReal) (j : ℕ) (z : X) : ℝ :=
  sInf (Set.range (metricInfimumGenericKernel q j z))

private theorem metric_infimum_trunc_nonneg (a : EReal)
    (ha : 0 ≤ a) (j : ℕ) :
    0 ≤ (min a ((j + 1 : ℕ) : EReal)).toReal := by
  have hm0 : (0 : EReal) ≤ ((j + 1 : ℕ) : EReal) := by
    exact_mod_cast (Nat.zero_le (j + 1))
  have hmin0 : (0 : EReal) ≤ min a ((j + 1 : ℕ) : EReal) := le_min ha hm0
  have hbot : min a ((j + 1 : ℕ) : EReal) ≠ ⊥ :=
    ne_bot_of_le_ne_bot (by simp : (0 : EReal) ≠ ⊥) hmin0
  have htop : min a ((j + 1 : ℕ) : EReal) ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top ((j + 1 : ℕ) : ℝ)) (min_le_right _ _)
  have hzero : (0 : EReal) ≠ ⊥ := by simp
  have hreal0 := EReal.toReal_le_toReal hmin0 hzero htop
  simpa using hreal0

private theorem metric_infimum_trunc_mono (a : EReal)
    (ha : 0 ≤ a) {j k : ℕ} (hjk : j ≤ k) :
    (min a ((j + 1 : ℕ) : EReal)).toReal ≤
      (min a ((k + 1 : ℕ) : EReal)).toReal := by
  have hjk' : j + 1 ≤ k + 1 := Nat.add_le_add_right hjk 1
  have hmin : min a ((j + 1 : ℕ) : EReal) ≤ min a ((k + 1 : ℕ) : EReal) :=
    min_le_min le_rfl (by exact_mod_cast hjk')
  have hjbot : min a ((j + 1 : ℕ) : EReal) ≠ ⊥ :=
    ne_bot_of_le_ne_bot (by simp : (0 : EReal) ≠ ⊥)
      (le_min ha (by exact_mod_cast (Nat.zero_le (j + 1))))
  have hktop : min a ((k + 1 : ℕ) : EReal) ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top ((k + 1 : ℕ) : ℝ)) (min_le_right _ _)
  exact EReal.toReal_le_toReal hmin hjbot hktop

private theorem metric_infimum_generic_kernel_nonneg {X : Type u}
    [MetricSpace X] (q : X → EReal) (hq : ∀ z, 0 ≤ q z)
    (j : ℕ) (z w : X) :
    0 ≤ metricInfimumGenericKernel q j z w := by
  unfold metricInfimumGenericKernel
  exact add_nonneg (metric_infimum_trunc_nonneg _ (hq _) j)
    (mul_nonneg (Nat.cast_nonneg _) dist_nonneg)

/-- The generic metric-space infimum estimate; see
(manuscript, `full:thm:weak-harnack`). -/
private theorem metric_infimum_generic_facts {X : Type u}
    [MetricSpace X] (hne : Nonempty X)
    (q : X → EReal) (hq : ∀ z, 0 ≤ q z) :
    let g : ℕ → X → ℝ := metricInfimumGenericG q
    (∀ j z, 0 ≤ (g j z : EReal) ∧
      (g j z : EReal) ≤ min (q z) ((j + 1 : ℕ) : EReal)) ∧
    (∀ z, Monotone (fun j => g j z)) ∧
    (∀ j, LipschitzWith (Real.toNNReal ((j + 1 : ℕ) : ℝ)) (g j)) := by
  dsimp only
  have hkernel_nonneg (j : ℕ) (z w : X) :
      0 ≤ metricInfimumGenericKernel q j z w :=
    metric_infimum_generic_kernel_nonneg q hq j z w
  have hkernel_bdd (j : ℕ) (z : X) :
      BddBelow (Set.range (metricInfimumGenericKernel q j z)) := by
    refine ⟨0, ?_⟩
    rintro a ⟨w, rfl⟩
    exact hkernel_nonneg j z w
  have hkernel_nonempty (j : ℕ) (z : X) :
      (Set.range (metricInfimumGenericKernel q j z)).Nonempty := by
    rcases hne with ⟨w⟩
    exact ⟨metricInfimumGenericKernel q j z w, ⟨w, rfl⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · intro j z
    constructor
    · apply EReal.coe_le_coe_iff.mpr
      apply le_csInf (hkernel_nonempty j z)
      rintro a ⟨w, rfl⟩
      exact hkernel_nonneg j z w
    · have hmem : metricInfimumGenericKernel q j z z ∈
          Set.range (metricInfimumGenericKernel q j z) := ⟨z, rfl⟩
      have hself := csInf_le (hkernel_bdd j z) hmem
      have hself' : metricInfimumGenericG q j z ≤
          (min (q z) ((j + 1 : ℕ) : EReal)).toReal := by
        simpa [metricInfimumGenericG,
          metricInfimumGenericKernel, dist_self] using hself
      have htrunc_top : min (q z) ((j + 1 : ℕ) : EReal) ≠ ⊤ :=
        ne_top_of_le_ne_top (EReal.coe_ne_top ((j + 1 : ℕ) : ℝ)) (min_le_right _ _)
      have htrunc_bot : min (q z) ((j + 1 : ℕ) : EReal) ≠ ⊥ :=
        ne_bot_of_le_ne_bot (by simp : (0 : EReal) ≠ ⊥)
          (le_min (hq z) (by exact_mod_cast (Nat.zero_le (j + 1))))
      have hcast := EReal.coe_le_coe_iff.mpr hself'
      rw [EReal.coe_toReal htrunc_top htrunc_bot] at hcast
      exact hcast
  · intro z j k hjk
    apply le_csInf (hkernel_nonempty k z)
    rintro a ⟨w, rfl⟩
    have hcostj : metricInfimumGenericG q j z ≤
        metricInfimumGenericKernel q j z w :=
      csInf_le (hkernel_bdd j z) ⟨w, rfl⟩
    have htrunc := metric_infimum_trunc_mono (q w) (hq w) hjk
    have hcoeff : ((j + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.add_le_add_right hjk 1)
    calc
      metricInfimumGenericG q j z ≤
          metricInfimumGenericKernel q j z w := hcostj
      _ ≤ metricInfimumGenericKernel q k z w := by
        unfold metricInfimumGenericKernel
        exact add_le_add htrunc
          (mul_le_mul_of_nonneg_right hcoeff dist_nonneg)
  · intro j
    apply LipschitzWith.of_le_add_mul' ((j + 1 : ℕ) : ℝ)
    intro x y
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨a, ha, hwlt⟩ := Real.lt_sInf_add_pos (hkernel_nonempty j y) hε
    rcases ha with ⟨w, rfl⟩
    have hcostx := csInf_le (hkernel_bdd j x)
      (show metricInfimumGenericKernel q j x w ∈
        Set.range (metricInfimumGenericKernel q j x) from ⟨w, rfl⟩)
    have htriangle := dist_triangle x y w
    have hkernel_le : metricInfimumGenericKernel q j x w ≤
        metricInfimumGenericKernel q j y w +
          ((j + 1 : ℕ) : ℝ) * dist x y := by
      unfold metricInfimumGenericKernel
      calc
        _ ≤ (min (q w) ((j + 1 : ℕ) : EReal)).toReal +
              ((j + 1 : ℕ) : ℝ) * (dist x y + dist y w) :=
          add_le_add le_rfl
            (mul_le_mul_of_nonneg_left htriangle (Nat.cast_nonneg _))
        _ = _ := by ring
    have hcosty_lt : metricInfimumGenericKernel q j y w <
        metricInfimumGenericG q j y + ε := by
      simpa [metricInfimumGenericG] using hwlt
    calc
      metricInfimumGenericG q j x ≤
          metricInfimumGenericKernel q j x w := hcostx
      _ ≤ metricInfimumGenericKernel q j y w +
          ((j + 1 : ℕ) : ℝ) * dist x y := hkernel_le
      _ ≤ (metricInfimumGenericG q j y + ε) +
          ((j + 1 : ℕ) : ℝ) * dist x y :=
        add_le_add hcosty_lt.le le_rfl
      _ = metricInfimumGenericG q j y +
          ((j + 1 : ℕ) : ℝ) * dist x y + ε := by ring

private abbrev metricInfimumModelCarrier {n : ℕ}
    (Q : Set (PParabolic.Space n × ℝ)) :=
  {z : WithLp 1 (PParabolic.HilbertVec n × ℝ) //
    PParabolic.Analysis.Comparison.spaceTimeSumMetricChart n z ∈ Q}

private abbrev metricInfimumPhysicalCarrier {n : ℕ}
    (Q : Set (PParabolic.Space n × ℝ)) := {z // z ∈ Q}

private def metricInfimumModelQ {n : ℕ}
    (Q : Set (PParabolic.Space n × ℝ))
    (q : metricInfimumPhysicalCarrier Q → EReal) :
    metricInfimumModelCarrier Q → EReal :=
  fun z => q (PParabolic.Analysis.Comparison.spaceTimeSumMetricSubtypeHomeomorph Q z)

private def metricInfimumModelG {n : ℕ}
    (Q : Set (PParabolic.Space n × ℝ))
    (q : metricInfimumPhysicalCarrier Q → EReal)
    (j : ℕ) (z : metricInfimumModelCarrier Q) : ℝ :=
  metricInfimumGenericG (metricInfimumModelQ Q q) j z

/-- The fixed clipped metric infimum on the physical subtype; see
(manuscript, `full:thm:weak-harnack`). -/
noncomputable def spaceTimeInfimalMinorant {n : ℕ}
    (Q : Set (PParabolic.Space n × ℝ))
    (q : {z : PParabolic.Space n × ℝ // z ∈ Q} → EReal) :
    ℕ → {z : PParabolic.Space n × ℝ // z ∈ Q} → ℝ :=
  fun j z => sInf (Set.range fun w : {z : PParabolic.Space n × ℝ // z ∈ Q} =>
    (min (q w) ((j + 1 : ℕ) : EReal)).toReal +
      ((j + 1 : ℕ) : ℝ) *
        (PParabolic.spatialLength (z.1.1 - w.1.1) + |z.1.2 - w.1.2|))

private theorem metric_infimum_model_eq_physical {n : ℕ}
    (Q : Set (PParabolic.Space n × ℝ))
    (hQopen : IsOpen Q) (hQnonempty : Q.Nonempty)
    (q : metricInfimumPhysicalCarrier Q → EReal)
    (j : ℕ) (z : metricInfimumModelCarrier Q) :
    metricInfimumModelG Q q j z =
      spaceTimeInfimalMinorant Q q j (PParabolic.Analysis.Comparison.spaceTimeSumMetricSubtypeHomeomorph Q z) := by
  classical
  obtain ⟨_, _, hdist, _, _⟩ := PParabolic.Analysis.Comparison.spaceTimeSumMetric_subtype_properties hQopen hQnonempty
  let e := PParabolic.Analysis.Comparison.spaceTimeSumMetricSubtypeHomeomorph Q
  have hcost (w : metricInfimumModelCarrier Q) :
      metricInfimumGenericKernel (metricInfimumModelQ Q q) j z w =
        (min (q (PParabolic.Analysis.Comparison.spaceTimeSumMetricSubtypeHomeomorph Q w))
          ((j + 1 : ℕ) : EReal)).toReal +
          ((j + 1 : ℕ) : ℝ) *
            (PParabolic.spatialLength
              ((PParabolic.Analysis.Comparison.spaceTimeSumMetricSubtypeHomeomorph Q z).1.1 -
                (PParabolic.Analysis.Comparison.spaceTimeSumMetricSubtypeHomeomorph Q w).1.1) +
              |(PParabolic.Analysis.Comparison.spaceTimeSumMetricSubtypeHomeomorph Q z).1.2 -
                (PParabolic.Analysis.Comparison.spaceTimeSumMetricSubtypeHomeomorph Q w).1.2|) := by
    unfold metricInfimumGenericKernel metricInfimumModelQ
    rw [hdist z w]
    have hchart (v : metricInfimumModelCarrier Q) :
        (PParabolic.Analysis.Comparison.spaceTimeSumMetricSubtypeHomeomorph Q v).1 =
          PParabolic.Analysis.Comparison.spaceTimeSumMetricChart n v.1 := rfl
    rw [← hchart z, ← hchart w]
  have hrange :
      Set.range (metricInfimumGenericKernel
        (metricInfimumModelQ Q q) j z) =
        Set.range (fun w : metricInfimumPhysicalCarrier Q =>
          (min (q w) ((j + 1 : ℕ) : EReal)).toReal +
            ((j + 1 : ℕ) : ℝ) *
              (PParabolic.spatialLength ((e z).1.1 - w.1.1) +
                |(e z).1.2 - w.1.2|)) := by
    ext a
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨e w, by simpa only [e] using (hcost w).symm⟩
    · rintro ⟨w, rfl⟩
      refine ⟨e.symm w, ?_⟩
      simpa only [e, Homeomorph.apply_symm_apply] using hcost (e.symm w)
  rw [metricInfimumModelG, metricInfimumGenericG,
    spaceTimeInfimalMinorant, hrange]

/-- The physical sum-metric family and arbitrary metric-space infimum theorem;
see (manuscript, `full:thm:weak-harnack`). -/
theorem spaceTimeInfimalMinorant_properties {n : ℕ}
    (Q : Set (PParabolic.Space n × ℝ)) (hQopen : IsOpen Q)
    (hQnonempty : Q.Nonempty)
    (q : {z : PParabolic.Space n × ℝ // z ∈ Q} → EReal)
    (hq : ∀ z, 0 ≤ q z) :
    (∀ {X : Type u} [MetricSpace X] [Nonempty X]
      (q : X → EReal) (_hq : ∀ z, 0 ≤ q z),
      let g : ℕ → X → ℝ := fun j z =>
        sInf (Set.range fun w : X =>
          (min (q w) ((j + 1 : ℕ) : EReal)).toReal +
            ((j + 1 : ℕ) : ℝ) * dist z w);
      (∀ j z, 0 ≤ (g j z : EReal) ∧
        (g j z : EReal) ≤ min (q z) ((j + 1 : ℕ) : EReal)) ∧
      (∀ z, Monotone (fun j => g j z)) ∧
      (∀ j, LipschitzWith (Real.toNNReal ((j + 1 : ℕ) : ℝ)) (g j))) ∧
    (∀ j z, 0 ≤ ((spaceTimeInfimalMinorant Q q j z : ℝ) : EReal) ∧
      ((spaceTimeInfimalMinorant Q q j z : ℝ) : EReal) ≤
        min (q z) ((j + 1 : ℕ) : EReal)) ∧
    (∀ z, Monotone (fun j => spaceTimeInfimalMinorant Q q j z)) ∧
    (∀ j, LipschitzWith (Real.toNNReal ((j + 1 : ℕ) : ℝ))
      (fun z : {z : WithLp 1 (PParabolic.HilbertVec n × ℝ) //
        PParabolic.Analysis.Comparison.spaceTimeSumMetricChart n z ∈ Q} =>
          spaceTimeInfimalMinorant Q q j
            (PParabolic.Analysis.Comparison.spaceTimeSumMetricSubtypeHomeomorph Q z))) ∧
    (∀ j, Continuous (spaceTimeInfimalMinorant Q q j)) ∧
    (∀ j z, spaceTimeInfimalMinorant Q q j z =
      sInf (Set.range fun w : {z : PParabolic.Space n × ℝ // z ∈ Q} =>
        (min (q w) ((j + 1 : ℕ) : EReal)).toReal +
          ((j + 1 : ℕ) : ℝ) *
            (PParabolic.spatialLength (z.1.1 - w.1.1) + |z.1.2 - w.1.2|))) := by
  classical
  rcases PParabolic.Analysis.Comparison.spaceTimeSumMetric_subtype_properties hQopen hQnonempty with ⟨_, hXnonempty, _, _, _⟩
  have hqModel : ∀ z : metricInfimumModelCarrier Q,
      0 ≤ metricInfimumModelQ Q q z := fun z => hq _
  have hmodel := metric_infimum_generic_facts
    hXnonempty (metricInfimumModelQ Q q) hqModel
  let e := PParabolic.Analysis.Comparison.spaceTimeSumMetricSubtypeHomeomorph Q
  have hpoint (j : ℕ) (z : metricInfimumPhysicalCarrier Q) :
      metricInfimumGenericG (metricInfimumModelQ Q q) j (e.symm z) =
        spaceTimeInfimalMinorant Q q j z := by
    simpa only [metricInfimumModelG, e, Homeomorph.apply_symm_apply] using
      metric_infimum_model_eq_physical Q hQopen hQnonempty q j (e.symm z)
  refine ⟨?_, ?_⟩
  · intro X instMetric instNonempty qX hqX
    exact metric_infimum_generic_facts instNonempty qX hqX
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro j z
      have hz := hmodel.1 j (e.symm z)
      rw [hpoint j z] at hz
      simpa only [metricInfimumModelQ, e,
        Homeomorph.apply_symm_apply] using hz
    · intro z j k hjk
      change spaceTimeInfimalMinorant Q q j z ≤ spaceTimeInfimalMinorant Q q k z
      rw [← hpoint j z, ← hpoint k z]
      exact hmodel.2.1 (e.symm z) hjk
    · intro j
      have hpull :
          (fun z : metricInfimumModelCarrier Q =>
            spaceTimeInfimalMinorant Q q j (e z)) =
          metricInfimumGenericG (metricInfimumModelQ Q q) j := by
        funext z
        simpa only [e, Homeomorph.symm_apply_apply] using (hpoint j (e z)).symm
      rw [hpull]
      exact hmodel.2.2 j
    · intro j
      have hcont : Continuous
          (fun z : metricInfimumPhysicalCarrier Q =>
            metricInfimumGenericG (metricInfimumModelQ Q q) j (e.symm z)) :=
        (hmodel.2.2 j).continuous.comp e.symm.continuous
      have hfun :
          (fun z : metricInfimumPhysicalCarrier Q =>
            spaceTimeInfimalMinorant Q q j z) =
          (fun z => metricInfimumGenericG
            (metricInfimumModelQ Q q) j (e.symm z)) := by
        funext z
        exact (hpoint j z).symm
      change Continuous (fun z : metricInfimumPhysicalCarrier Q =>
        spaceTimeInfimalMinorant Q q j z)
      rw [hfun]
      exact hcont
    · intro j z
      rfl

/-- Named physical specialization of `spaceTimeInfimalMinorant_properties`;
see (manuscript, `full:thm:weak-harnack`). -/
theorem spaceTimeInfimalMinorant_physical_properties {n : ℕ}
    (Q : Set (PParabolic.Space n × ℝ)) (hQopen : IsOpen Q)
    (hQnonempty : Q.Nonempty)
    (q : {z : PParabolic.Space n × ℝ // z ∈ Q} → EReal)
    (hq : ∀ z, 0 ≤ q z) :
    (∀ j z, 0 ≤ ((spaceTimeInfimalMinorant Q q j z : ℝ) : EReal) ∧
      ((spaceTimeInfimalMinorant Q q j z : ℝ) : EReal) ≤
        min (q z) ((j + 1 : ℕ) : EReal)) ∧
    (∀ z, Monotone (fun j => spaceTimeInfimalMinorant Q q j z)) ∧
    (∀ j, LipschitzWith (Real.toNNReal ((j + 1 : ℕ) : ℝ))
      (fun z : {z : WithLp 1 (PParabolic.HilbertVec n × ℝ) //
        PParabolic.Analysis.Comparison.spaceTimeSumMetricChart n z ∈ Q} =>
          spaceTimeInfimalMinorant Q q j
            (PParabolic.Analysis.Comparison.spaceTimeSumMetricSubtypeHomeomorph Q z))) ∧
    (∀ j, Continuous (spaceTimeInfimalMinorant Q q j)) ∧
    (∀ j z, spaceTimeInfimalMinorant Q q j z =
      sInf (Set.range fun w : {z : PParabolic.Space n × ℝ // z ∈ Q} =>
        (min (q w) ((j + 1 : ℕ) : EReal)).toReal +
          ((j + 1 : ℕ) : ℝ) *
            (PParabolic.spatialLength (z.1.1 - w.1.1) + |z.1.2 - w.1.2|))) := by
  exact (spaceTimeInfimalMinorant_properties.{0} Q hQopen hQnonempty q hq).2


private def metricInfimumLimitKernel {n : ℕ}
    (Q : Set (PParabolic.Space n × ℝ))
    (q : {z : PParabolic.Space n × ℝ // z ∈ Q} → EReal)
    (j : ℕ) (z w : {z : PParabolic.Space n × ℝ // z ∈ Q}) : ℝ :=
  (min (q w) ((j + 1 : ℕ) : EReal)).toReal +
    ((j + 1 : ℕ) : ℝ) *
      (PParabolic.spatialLength (z.1.1 - w.1.1) + |z.1.2 - w.1.2|)

private theorem metric_infimum_limit_lower {n : ℕ}
    (Q : Set (PParabolic.Space n × ℝ)) (hQopen : IsOpen Q)
    (hQnonempty : Q.Nonempty)
    (q : {z : PParabolic.Space n × ℝ // z ∈ Q} → EReal)
    (hq : ∀ z, 0 ≤ q z) (hqlsc : LowerSemicontinuous q)
    (z : {z : PParabolic.Space n × ℝ // z ∈ Q}) {a : EReal} (ha : a < q z) :
    ∀ᶠ j : ℕ in atTop,
      a < ((PParabolic.Analysis.spaceTimeInfimalMinorant Q q j z : ℝ) : EReal) := by
  classical
  obtain ⟨r, har, hrq⟩ := EReal.exists_between_coe_real ha
  let homeo := PParabolic.Analysis.Comparison.spaceTimeSumMetricSubtypeHomeomorph Q
  let phys := {z : PParabolic.Space n × ℝ // z ∈ Q}
  let dsum : phys → phys → ℝ := fun x y =>
    PParabolic.spatialLength (x.1.1 - y.1.1) + |x.1.2 - y.1.2|
  have hchartVal (x : phys) :
      PParabolic.Analysis.Comparison.spaceTimeSumMetricChart n
          (homeo.symm x).1 = x.1 := by
    change (homeo (homeo.symm x)).1 = x.1
    exact congrArg Subtype.val (homeo.apply_symm_apply x)
  have hsum := PParabolic.Analysis.Comparison.spaceTimeSumMetric_subtype_properties hQopen hQnonempty
  have hdist (x y : phys) : dist (homeo.symm x) (homeo.symm y) = dsum x y := by
    have h := hsum.2.2.1 (homeo.symm x) (homeo.symm y)
    rw [hchartVal x, hchartVal y] at h
    exact h
  have hdistRev (x y : phys) : dist (homeo.symm y) (homeo.symm x) = dsum x y := by
    rw [dist_comm, hdist]
  let openLevel : Set phys := q ⁻¹' Ioi (r : EReal)
  have hopenLevel : IsOpen openLevel := by
    exact hqlsc.isOpen_preimage (r : EReal)
  have hzLevel : z ∈ openLevel := by
    exact hrq
  have hopenModel : IsOpen (homeo ⁻¹' openLevel) :=
    hopenLevel.preimage homeo.continuous
  have hmodelMem : homeo.symm z ∈ homeo ⁻¹' openLevel := by
    change homeo (homeo.symm z) ∈ openLevel
    rw [Homeomorph.apply_symm_apply]
    exact hzLevel
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopenModel (homeo.symm z) hmodelMem
  have hlocal (w : phys) (hw : dsum z w < δ) : (r : EReal) < q w := by
    have hwball : homeo.symm w ∈ Metric.ball (homeo.symm z) δ := by
      rw [Metric.mem_ball]
      rw [hdistRev z w]
      exact hw
    have hwopen : homeo.symm w ∈ homeo ⁻¹' openLevel := hball hwball
    change homeo (homeo.symm w) ∈ openLevel at hwopen
    rw [Homeomorph.apply_symm_apply] at hwopen
    exact hwopen
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt r
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge (r / δ)
  let N := max N₁ N₂
  have hdistNonneg (w : phys) : 0 ≤ dsum z w := by
    rw [← hdist z w]
    exact dist_nonneg
  have hkernel (j : ℕ) (hj : N ≤ j) (w : phys) :
      r ≤ metricInfimumLimitKernel Q q j z w := by
    let cap : EReal := ((j + 1 : ℕ) : EReal)
    have hcap0 : (0 : EReal) ≤ cap := by
      change (0 : EReal) ≤ ((j + 1 : ℕ) : EReal)
      exact_mod_cast (Nat.zero_le (j + 1))
    have hmin0 : (0 : EReal) ≤ min (q w) cap := le_min (hq w) hcap0
    have hbase0 : 0 ≤ (min (q w) cap).toReal := EReal.toReal_nonneg hmin0
    have hcapTop : cap ≠ ⊤ := by
      exact EReal.coe_ne_top ((j + 1 : ℕ) : ℝ)
    have hminTop : min (q w) cap ≠ ⊤ :=
      ne_top_of_le_ne_top hcapTop (min_le_right _ _)
    have hN₁j : N₁ ≤ j := le_trans (le_max_left N₁ N₂) hj
    have hrm : r < ((j + 1 : ℕ) : ℝ) := by
      have hN₁cast : (N₁ : ℝ) ≤ (j : ℝ) := by exact_mod_cast hN₁j
      have hjlt : (j : ℝ) < ((j + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.lt_succ_self j
      exact hN₁.trans_le (hN₁cast.trans (le_of_lt hjlt))
    have hN₂j : N₂ ≤ j := le_trans (le_max_right N₁ N₂) hj
    have hN₂cast : (N₂ : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.le_trans hN₂j (Nat.le_succ j))
    have hrfar : r ≤ ((j + 1 : ℕ) : ℝ) * δ := by
      have hquot : r / δ ≤ (N₂ : ℝ) := hN₂
      have hN₂delta : r ≤ (N₂ : ℝ) * δ := (div_le_iff₀ hδ).mp hquot
      exact hN₂delta.trans (mul_le_mul_of_nonneg_right hN₂cast hδ.le)
    by_cases hclose : dsum z w < δ
    · have hqw := hlocal w hclose
      have hcap : (r : EReal) < cap := by
        exact EReal.coe_lt_coe_iff.mpr hrm
      have htruncLT : (r : EReal) < min (q w) cap := lt_min hqw hcap
      have htrunc : r ≤ (min (q w) cap).toReal := by
        have h := EReal.toReal_le_toReal htruncLT.le (EReal.coe_ne_bot r) hminTop
        simpa using h
      dsimp [metricInfimumLimitKernel, cap]
      exact htrunc.trans (le_add_of_nonneg_right
        (mul_nonneg (by positivity) (hdistNonneg w)))
    · have hfar : δ ≤ dsum z w := le_of_not_gt hclose
      have hcost : r ≤ ((j + 1 : ℕ) : ℝ) * dsum z w := by
        exact hrfar.trans (mul_le_mul_of_nonneg_left hfar (Nat.cast_nonneg _))
      dsimp [metricInfimumLimitKernel, cap]
      exact hcost.trans (le_add_of_nonneg_left hbase0)
  have hformula (j : ℕ) (x : phys) :
      PParabolic.Analysis.spaceTimeInfimalMinorant Q q j x =
        sInf (Set.range (metricInfimumLimitKernel Q q j x)) := by
    have h := (PParabolic.Analysis.spaceTimeInfimalMinorant_physical_properties
      Q hQopen hQnonempty q hq).2.2.2.2 j x
    change PParabolic.Analysis.spaceTimeInfimalMinorant Q q j x =
      sInf (Set.range fun w : phys =>
        (min (q w) ((j + 1 : ℕ) : EReal)).toReal +
          ((j + 1 : ℕ) : ℝ) * dsum x w)
    exact h
  have hrange (j : ℕ) (x : phys) :
      (Set.range (metricInfimumLimitKernel Q q j x)).Nonempty := by
    rcases hQnonempty with ⟨x₀, hx₀⟩
    exact ⟨metricInfimumLimitKernel Q q j x ⟨x₀, hx₀⟩,
      ⟨⟨x₀, hx₀⟩, rfl⟩⟩
  filter_upwards [eventually_ge_atTop N] with j hj
  have hge : r ≤ PParabolic.Analysis.spaceTimeInfimalMinorant Q q j z := by
    rw [hformula]
    apply le_csInf (hrange j z)
    rintro _ ⟨w, rfl⟩
    exact hkernel j hj w
  exact har.trans_le ((EReal.coe_le_coe_iff).2 hge)

/-- The fixed infimal convolutions converge pointwise in the physical open
subtype, including at values equal to `⊤`; see (manuscript,
`full:thm:weak-harnack`). -/
theorem tendsto_spaceTimeInfimalMinorant {n : ℕ}
    (Q : Set (PParabolic.Space n × ℝ)) (hQopen : IsOpen Q)
    (hQnonempty : Q.Nonempty)
    (q : {z : PParabolic.Space n × ℝ // z ∈ Q} → EReal)
    (hq : ∀ z, 0 ≤ q z) (hqlsc : LowerSemicontinuous q) :
    ∀ z, Tendsto
      (fun j : ℕ =>
        ((PParabolic.Analysis.spaceTimeInfimalMinorant Q q j z : ℝ) : EReal))
      atTop (𝓝 (q z)) := by
  have happrox := PParabolic.Analysis.spaceTimeInfimalMinorant_physical_properties
    Q hQopen hQnonempty q hq
  intro z
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact metric_infimum_limit_lower Q hQopen hQnonempty q hq hqlsc z ha
  · intro a ha
    filter_upwards with j
    have hbound := happrox.1 j z
    have hle :
        ((PParabolic.Analysis.spaceTimeInfimalMinorant Q q j z : ℝ) : EReal) ≤ q z :=
      hbound.2.trans (min_le_left _ _)
    exact hle.trans_lt ha


end PParabolic.Analysis
