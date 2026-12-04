/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
public import Mathlib.Topology.MetricSpace.Basic

/-! Reusable continuity gluing and boundary extension lemmas. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter
open scoped Topology

namespace PParabolic.Analysis

/-- Glues compatible continuous real-valued functions on an open cover. -/
theorem exists_continuousOn_eqOn_of_open_cover
    {α : Type*} [MetricSpace α] {Q : Set α} (hQ : IsOpen Q)
    {ι : Type*} (C : ι → Set α) (hCopen : ∀ i, IsOpen (C i))
    (hCQ : ∀ i, C i ⊆ Q) (hcover : Q ⊆ ⋃ i, C i)
    (V : ι → α → ℝ) (hVcont : ∀ i, ContinuousOn (V i) (C i))
    (hcompat : ∀ i j, EqOn (V i) (V j) (C i ∩ C j)) :
    ∃ W : α → ℝ, ContinuousOn W Q ∧ ∀ i, EqOn W (V i) (C i) := by
  classical
  let pick : Q → ι := fun y => Classical.choose (mem_iUnion.mp (hcover y.property))
  have hpick (y : Q) : y.1 ∈ C (pick y) :=
    Classical.choose_spec (mem_iUnion.mp (hcover y.property))
  let W : α → ℝ := fun y => if hy : y ∈ Q then V (pick ⟨y, hy⟩) y else 0
  have hpatch (i : ι) : EqOn W (V i) (C i) := by
    intro y hy
    have hyQ : y ∈ Q := hCQ i hy
    let yi : Q := ⟨y, hyQ⟩
    have hyPick : y ∈ C (pick yi) := hpick yi
    have hEq := hcompat (pick yi) i ⟨hyPick, hy⟩
    simpa [W, yi, hyQ] using hEq
  have hWcont : ContinuousOn W Q := hQ.continuousOn_iff.mpr (by
    intro y hyQ
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hyQ)
    have hconti : ContinuousAt (V i) y := (hCopen i).continuousOn_iff.mp (hVcont i) hi
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.continuousAt_iff.mp hconti ε hε
    obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.mem_nhds_iff.mp ((hCopen i).mem_nhds hi)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
    intro z hdist
    have hzC : z ∈ C i := hball₂ (Metric.mem_ball.mpr (hdist.trans_le (min_le_right _ _)))
    have hzQ : z ∈ Q := hCQ i hzC
    have hdistV : dist (V i z) (V i y) < ε :=
      hball₁ (Metric.mem_ball.mpr (hdist.trans_le (min_le_left _ _)))
    have hWy := hpatch i hi
    have hWz := hpatch i hzC
    rw [hWz, hWy]
    exact hdistV)
  exact ⟨W, hWcont, hpatch⟩

/-- Adjoining the initial datum preserves continuity when the error is bounded linearly in time. -/
theorem continuousOn_attach_initial_slice_of_abs_sub_le
    {n : ℕ} {D : Set (PParabolic.Space n)} {τ T : ℝ}
    (hD : IsOpen D) (hτT : τ < T)
    (Wtop : PParabolic.Space n × ℝ → ℝ)
    (hWtop : ContinuousOn Wtop (D ×ˢ Ioi τ))
    (q₀ : PParabolic.Space n → ℝ) (hq₀ : ContinuousOn q₀ D)
    (C : ℝ) (hC : 0 ≤ C)
    (hbarrier : ∀ x ∈ D, ∀ t : PParabolic.FunctionSpaces.Evolution.Time τ T,
      |Wtop (x,t.val) - q₀ x| ≤ C * (t.val - τ)) :
    ContinuousOn (fun z : PParabolic.Space n × ℝ =>
      if z.2 = τ then q₀ z.1 else Wtop z) (D ×ˢ Icc τ T) := by
  let K : Set (PParabolic.Space n × ℝ) := D ×ˢ Icc τ T
  let f : K → ℝ := fun z => if z.1.2 = τ then q₀ z.1.1 else Wtop z.1
  apply continuousOn_iff_continuous_domRestrict.mpr
  change Continuous f
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hbottom : z.1.2 = τ
  · apply Metric.continuousAt_iff.mpr
    intro ε hε
    let x : PParabolic.Space n := z.1.1
    have hx : x ∈ D := z.2.1
    let π : K → PParabolic.Space n := fun w => w.1.1
    let πD : K → D := fun w => ⟨w.1.1, w.2.1⟩
    let θ : K → ℝ := fun w => w.1.2
    have hπ : Continuous π := continuous_fst.comp continuous_subtype_val
    have hπD : Continuous πD := by
      apply hπ.subtype_mk
    have hθ : Continuous θ := continuous_snd.comp continuous_subtype_val
    have hqdom : Continuous (D.domRestrict q₀) :=
      continuousOn_iff_continuous_domRestrict.mp hq₀
    have hqpath : ContinuousAt (fun w : K => q₀ (πD w)) z :=
      hqdom.continuousAt.comp hπD.continuousAt
    have hθpath : ContinuousAt θ z := hθ.continuousAt
    obtain ⟨δq, hδq, hballq⟩ :=
      Metric.continuousAt_iff.mp hqpath (ε / 2) (by linarith)
    let η : ℝ := min (ε / (2 * (C + 1))) ((T - τ) / 2)
    have hη : 0 < η := by dsimp [η]; positivity
    obtain ⟨δt, hδt, hballt⟩ :=
      Metric.continuousAt_iff.mp hθpath η hη
    refine ⟨min δq δt, lt_min hδq hδt, ?_⟩
    intro w hdist
    have hdistq : dist (q₀ (π w)) (q₀ x) < ε / 2 := by
      have hdist' : dist w z < δq := hdist.trans_le (min_le_left _ _)
      have := hballq (Metric.mem_ball.mpr hdist')
      simpa [πD, x] using this
    have hdistθ : dist (θ w) τ < η := by
      have hdist' : dist w z < δt := hdist.trans_le (min_le_right _ _)
      have := hballt (Metric.mem_ball.mpr hdist')
      simpa [θ, hbottom] using this
    have hwt : τ ≤ w.1.2 := w.2.2.1
    have htimegap : w.1.2 - τ < η := by
      rw [Real.dist_eq] at hdistθ
      rw [abs_of_nonneg (sub_nonneg.mpr hwt)] at hdistθ
      exact hdistθ
    have hnear : dist (f w) (q₀ x) < ε := by
      by_cases hwtbottom : w.1.2 = τ
      · have heq : f w = q₀ (π w) := by simp [f, hwtbottom, π]
        rw [heq]
        nlinarith
      · have hwtlt : τ < w.1.2 := lt_of_le_of_ne hwt (Ne.symm hwtbottom)
        have hwtT : w.1.2 < T := by
          have : w.1.2 - τ < (T - τ) / 2 :=
            lt_of_lt_of_le htimegap (min_le_right _ _)
          linarith
        let t : PParabolic.FunctionSpaces.Evolution.Time τ T :=
          ⟨w.1.2, ⟨hwtlt, hwtT⟩⟩
        have hb := hbarrier w.1.1 w.2.1 t
        have hfirst : dist (Wtop w.1) (q₀ (π w)) < ε / 2 := by
          rw [Real.dist_eq]
          have hmul : C * (w.1.2 - τ) < ε / 2 := by
            have hC' : C ≤ C + 1 := by linarith
            have hCpos : 0 < C + 1 := by linarith
            calc
              C * (w.1.2 - τ) ≤ (C + 1) * (w.1.2 - τ) :=
                mul_le_mul_of_nonneg_right hC' (sub_nonneg.mpr hwt)
              _ < (C + 1) * η := mul_lt_mul_of_pos_left htimegap hCpos
              _ ≤ ε / 2 := by
                calc
                  (C + 1) * η ≤ (C + 1) * (ε / (2 * (C + 1))) :=
                    mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith)
                  _ = ε / 2 := by field_simp
          have hb' : |Wtop w.1 - q₀ (π w)| ≤ C * (w.1.2 - τ) := by
            simpa [π] using hb
          exact lt_of_le_of_lt hb' hmul
        have heq : f w = Wtop w.1 := by
          simp [f, hwtbottom]
        rw [heq]
        calc
          dist (Wtop w.1) (q₀ x) ≤
              dist (Wtop w.1) (q₀ (π w)) + dist (q₀ (π w)) (q₀ x) := dist_triangle _ _ _
          _ < ε / 2 + ε / 2 := add_lt_add hfirst hdistq
          _ = ε := by ring
    simpa [f, hbottom] using hnear
  · have htimegt : τ < z.1.2 := lt_of_le_of_ne z.2.2.1 (Ne.symm hbottom)
    have hqtop : z.1 ∈ D ×ˢ Ioi τ := ⟨z.2.1, htimegt⟩
    have hset : IsOpen ((Subtype.val : K → PParabolic.Space n × ℝ) ⁻¹'
        (D ×ˢ Ioi τ)) := (hD.prod isOpen_Ioi).preimage continuous_subtype_val
    have hevent : ∀ᶠ w : K in 𝓝 z, f w = Wtop w.1 := by
      filter_upwards [hset.mem_nhds hqtop] with w hw
      simp [f, ne_of_gt (show τ < w.1.2 from hw.2)]
    have hznhds : D ×ˢ Ioi τ ∈ 𝓝 z.1 := (hD.prod isOpen_Ioi).mem_nhds hqtop
    have hWca : ContinuousAt Wtop z.1 := hWtop.continuousAt hznhds
    exact (hWca.comp continuous_subtype_val.continuousAt).congr_of_eventuallyEq hevent

/-- Extends continuously by zero to the lateral boundary under a continuous cap vanishing on the frontier. -/
theorem continuousOn_lateral_zero_extension_of_le
    {n : ℕ} {D : Set (PParabolic.Space n)} {τ T : ℝ}
    (hD : IsOpen D)
    (W : PParabolic.Space n × ℝ → ℝ)
    (hWcont : ContinuousOn W (D ×ˢ Icc τ T))
    (cap : PParabolic.Space n → ℝ)
    (hcapcont : ContinuousOn cap (closure D))
    (hcapboundary : ∀ x ∈ frontier D, cap x = 0)
    (hcapnonneg : ∀ x ∈ closure D, 0 ≤ cap x)
    (hbound : ∀ x ∈ D, ∀ t ∈ Icc τ T, 0 ≤ W (x,t) ∧ W (x,t) ≤ cap x) :
    ContinuousOn (fun z : PParabolic.Space n × ℝ =>
      D.indicator (fun x => W (x,z.2)) z.1) (closure D ×ˢ Icc τ T) := by
  classical
  let K : Set (PParabolic.Space n × ℝ) := closure D ×ˢ Icc τ T
  let f : K → ℝ := fun z => if z.1.1 ∈ D then W z.1 else 0
  apply continuousOn_iff_continuous_domRestrict.mpr
  change Continuous f
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hzD : z.1.1 ∈ D
  · let Q : Set (PParabolic.Space n × ℝ) := D ×ˢ Icc τ T
    let qz : Q := ⟨z.1, hzD, z.2.2⟩
    let Qsub := {w : K // w.1.1 ∈ D}
    let zsub : Qsub := ⟨z, hzD⟩
    have hWdom : Continuous (Q.domRestrict W) :=
      continuousOn_iff_continuous_domRestrict.mp hWcont
    have htoQ : Continuous (fun w : Qsub => (⟨w.1.1, w.2, w.1.2.2⟩ : Q)) := by
      have hval : Continuous (fun w : Qsub => w.1.1) :=
        continuous_subtype_val.comp continuous_subtype_val
      exact hval.subtype_mk (fun w => ⟨w.2, w.1.2.2⟩)
    have hlocal : Continuous (fun w : Qsub => W w.1.1) := hWdom.comp htoQ
    have hlocalAt : ContinuousAt (fun w : Qsub => W w.1.1) zsub := hlocal.continuousAt
    have hspaceOpen : IsOpen ((Subtype.val : K → PParabolic.Space n × ℝ) ⁻¹'
        (D ×ˢ (Set.univ : Set ℝ))) :=
      (hD.prod isOpen_univ).preimage continuous_subtype_val
    have hzspace : z ∈ (Subtype.val : K → PParabolic.Space n × ℝ) ⁻¹'
        (D ×ˢ (Set.univ : Set ℝ)) := ⟨hzD, mem_univ _⟩
    obtain ⟨δD, hδD, hballD⟩ :=
      Metric.mem_nhds_iff.mp (hspaceOpen.mem_nhds hzspace)
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hlocalAt ε hε
    refine ⟨min δ δD, lt_min hδ hδD, ?_⟩
    intro w hdist
    have hdistD : dist w z < δD := hdist.trans_le (min_le_right _ _)
    have hwD : w.1.1 ∈ D := (hballD (Metric.mem_ball.mpr hdistD)).1
    let wsub : Qsub := ⟨w, hwD⟩
    have hdist' : dist wsub zsub < δ := by
      have hh := hdist.trans_le (min_le_left _ _)
      change dist (wsub.val : K) zsub.val < δ
      exact hh
    have hval := hball (Metric.mem_ball.mpr hdist')
    have hf : f w = W w.1 := by simp [f, hwD]
    have hz : f z = W z.1 := by simp [f, hzD]
    rw [hf, hz]
    simpa using hval
  · have hzfront : z.1.1 ∈ frontier D := by
      change z.1.1 ∈ closure D ∧ z.1.1 ∉ interior D
      exact ⟨z.2.1, fun hzint => hzD (hD.interior_eq ▸ hzint)⟩
    have hcap0 : cap z.1.1 = 0 := hcapboundary z.1.1 hzfront
    let π : K → PParabolic.Space n := fun w => w.1.1
    have hπ : Continuous π := by
      dsimp [π]
      exact continuous_fst.comp continuous_subtype_val
    have hcapdom : Continuous ((closure D).domRestrict cap) :=
      continuousOn_iff_continuous_domRestrict.mp hcapcont
    have hcapPath : ContinuousAt (fun w : K => cap (π w)) z := by
      have hπD : Continuous (fun w : K => (⟨π w, w.2.1⟩ : closure D)) :=
        hπ.subtype_mk (fun w => w.2.1)
      exact hcapdom.continuousAt.comp hπD.continuousAt
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcapPath ε hε
    refine ⟨δ, hδ, ?_⟩
    intro w hdist
    have hcapclose : dist (cap (π w)) 0 < ε := by
      have hh := hball (Metric.mem_ball.mpr hdist)
      change dist (cap (π w)) (cap (π z)) < ε at hh
      have hπz : π z = z.1.1 := rfl
      rw [hπz, hcap0] at hh
      exact hh
    by_cases hwD : w.1.1 ∈ D
    · have hwb := hbound w.1.1 hwD w.1.2 w.2.2
      have hcapw : 0 ≤ cap (π w) := hcapnonneg (π w) w.2.1
      have hle : |W w.1| ≤ cap (π w) := by
        rw [abs_of_nonneg hwb.1]
        exact hwb.2
      have hfw : f w = W w.1 := by simp [f, hwD]
      have hfz : f z = 0 := by simp [f, hzD]
      have hcaplt : cap (π w) < ε := by
        have hh : |cap (π w)| < ε := by simpa [Real.dist_eq] using hcapclose
        simpa [abs_of_nonneg hcapw] using hh
      have hWnonneg : 0 ≤ W w.1 := by simpa using hwb.1
      have hWle : W w.1 ≤ cap (π w) := by simpa [π] using hwb.2
      rw [hfw, hfz, Real.dist_eq, sub_zero, abs_of_nonneg hWnonneg]
      exact hWle.trans_lt hcaplt
    · have hfw : f w = 0 := by simp [f, hwD]
      have hfz : f z = 0 := by simp [f, hzD]
      rw [hfw, hfz]
      simpa using hε

end PParabolic.Analysis
