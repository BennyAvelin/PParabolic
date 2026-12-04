/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.FunctionSpaces.Sobolev.Periodic.ChartTransport
public import PParabolic.FunctionSpaces.Sobolev.WeakGradient
import Mathlib.Topology.Covering.AddCircle

@[expose] public section

open MeasureTheory Set Topology

namespace PParabolic.FunctionSpaces.Internal.Periodic

private theorem isOpenQuotientMap_coe (ℓ : ℝ) :
    IsOpenQuotientMap (fun x : ℝ => (x : AddCircle ℓ)) := by
  refine ⟨QuotientAddGroup.mk_surjective, AddCircle.continuous_mk' ℓ, ?_⟩
  exact (AddCircle.isCoveringMap_coe ℓ).isOpenMap

private theorem isOpenQuotientMap_quotient {n : ℕ} (ℓ : ℝ) :
    IsOpenQuotientMap (quotient (n := n) ℓ) := by
  change IsOpenQuotientMap
    (Pi.map (fun _ : Fin n => fun x : ℝ => (x : AddCircle ℓ)))
  exact IsOpenQuotientMap.piMap (fun _ => isOpenQuotientMap_coe ℓ)

theorem continuous_of_continuous_quotient_lift {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)]
    {E : Type*} [TopologicalSpace E] {f : FlatTorus n ℓ → E}
    (hf : Continuous (f ∘ quotient ℓ)) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro z
  let c : Space n := chartRep ℓ z
  have hc : c ∈ cube ℓ c := by
    change ∀ i, c i ∈ Ioo (c i - ℓ / 2) (c i + ℓ / 2)
    intro i
    rw [mem_Ioo]
    have hℓ : 0 < ℓ := Fact.out
    constructor <;> linarith
  have hcomp : ContinuousAt (fun x : Space n => f (quotient ℓ x)) c := by
    simpa [Function.comp_def] using hf.continuousAt
  have hsection : ContinuousAt (fun x : cube ℓ c => f (quotient ℓ x.1)) ⟨c, hc⟩ := by
    have hval : ContinuousAt (Subtype.val : cube ℓ c → Space n) ⟨c, hc⟩ :=
      continuousAt_subtype_val
    have h := hcomp.comp hval
    simpa [Function.comp_def] using h
  have hcont := (quotient_openEmbedding_cube ℓ c).continuousAt_iff.mp hsection
  have hpoint : quotient ℓ (⟨c, hc⟩ : cube ℓ c) = z := by
    change quotient ℓ (chartRep ℓ z) = z
    exact quotient_chartRep ℓ z
  simpa [hpoint] using hcont

def latticeShift {n : ℕ} (ℓ : ℝ) (k : Fin n → ℤ) : Space n :=
  fun i => (k i : ℝ) * ℓ

theorem quotient_eq_iff_latticeShift {n : ℕ} (ℓ : ℝ) (x y : Space n) :
    quotient ℓ x = quotient ℓ y ↔ ∃ k : Fin n → ℤ, x = y + latticeShift ℓ k := by
  constructor
  · intro h
    classical
    choose k hk using fun i : Fin n =>
      (AddSubgroup.mem_zmultiples_iff).1
        ((QuotientAddGroup.eq_iff_sub_mem).1 (congrFun h i))
    refine ⟨k, ?_⟩
    funext i
    dsimp [latticeShift]
    have hki : (k i : ℝ) * ℓ = x i - y i := by
      simpa using hk i
    linarith
  · rintro ⟨k, rfl⟩
    funext i
    simp [quotient, latticeShift]

noncomputable def periodize {n : ℕ} (ℓ : ℝ) [Fact (0 < ℓ)]
    (f : Space n × ℝ → ℝ) (z : FlatTorus n ℓ × ℝ) : ℝ :=
  ∑' k : Fin n → ℤ, f (chartRep ℓ z.1 + latticeShift ℓ k, z.2)

noncomputable def periodicGradient {n : ℕ} (ℓ : ℝ) [Fact (0 < ℓ)]
    (u : FlatTorus n ℓ → ℝ) : FlatTorus n ℓ → HilbertVec n :=
  fun z => HilbertVec.ofVec
    (fun i => fderiv ℝ (u ∘ quotient ℓ) (chartRep ℓ z) (basisVec i))

private theorem quotient_add_latticeShift {n : ℕ} (ℓ : ℝ) (x : Space n)
    (k : Fin n → ℤ) :
    quotient ℓ (x + latticeShift ℓ k) = quotient ℓ x := by
  apply (quotient_eq_iff_latticeShift ℓ _ _).2
  exact ⟨k, rfl⟩

private theorem fderiv_quotient_latticeShift {n : ℕ} (ℓ : ℝ) [Fact (0 < ℓ)]
    (u : FlatTorus n ℓ → ℝ) (x : Space n) (k : Fin n → ℤ) (i : Fin n) :
    fderiv ℝ (u ∘ quotient ℓ) (x + latticeShift ℓ k) (basisVec i) =
      fderiv ℝ (u ∘ quotient ℓ) x (basisVec i) := by
  have hfun : (fun y : Space n => (u ∘ quotient ℓ) (y + latticeShift ℓ k)) =
      (u ∘ quotient ℓ) := by
    funext y
    simp only [Function.comp_apply, quotient_add_latticeShift]
  have hder := congrArg (fun g : Space n → ℝ => fderiv ℝ g x (basisVec i)) hfun
  simpa only [fderiv_comp_add_right] using hder

theorem periodicGradient_pullback {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)]
    {u : FlatTorus n ℓ → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) (u ∘ quotient ℓ)) (x : Space n) :
    periodicGradient ℓ u (quotient ℓ x) =
      HilbertVec.ofVec (fun i => fderiv ℝ (u ∘ quotient ℓ) x (basisVec i)) := by
  let _hu := hu
  have hq : quotient ℓ (chartRep ℓ (quotient ℓ x)) = quotient ℓ x :=
    quotient_chartRep ℓ (quotient ℓ x)
  obtain ⟨k, hk⟩ := (quotient_eq_iff_latticeShift ℓ _ _).1 hq
  change HilbertVec.ofVec
      (fun i => fderiv ℝ (u ∘ quotient ℓ) (chartRep ℓ (quotient ℓ x)) (basisVec i)) = _
  apply congrArg HilbertVec.ofVec
  funext i
  rw [hk]
  exact fderiv_quotient_latticeShift ℓ u x k i

theorem continuous_periodicGradient {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)]
    {u : FlatTorus n ℓ → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) (u ∘ quotient ℓ)) :
    Continuous (periodicGradient ℓ u) := by
  apply continuous_of_continuous_quotient_lift
  change Continuous (fun x : Space n => periodicGradient ℓ u (quotient ℓ x))
  have hEq : (fun x : Space n => periodicGradient ℓ u (quotient ℓ x)) =
      (fun x => HilbertVec.ofVec
        (fun i => fderiv ℝ (u ∘ quotient ℓ) x (basisVec i))) := by
    funext x
    exact periodicGradient_pullback hu x
  rw [hEq]
  have hcoord : Continuous (fun x : Space n =>
      fun i => fderiv ℝ (u ∘ quotient ℓ) x (basisVec i)) := by
    apply continuous_pi
    intro i
    exact (hu.continuous_fderiv_apply (by simp)).comp
      (continuous_id.prodMk continuous_const)
  change Continuous (fun x : Space n => PParabolic.HilbertVec.ofVecL n
    (fun i => fderiv ℝ (u ∘ quotient ℓ) x (basisVec i)))
  exact (PParabolic.HilbertVec.ofVecL n).continuous.comp hcoord

private theorem finite_lattice_shifts {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {C K : Set (Space n)} (hC : IsCompact C) (hK : IsCompact K) :
    {k : Fin n → ℤ | ∃ x ∈ C, x + latticeShift ℓ k ∈ K}.Finite := by
  classical
  obtain ⟨RC, hRC⟩ := hC.isBounded.exists_norm_le
  obtain ⟨RK, hRK⟩ := hK.isBounded.exists_norm_le
  let B : ℝ := |RC| + |RK| + 1
  let N : ℤ := ⌈B / ℓ⌉
  apply (Set.Finite.pi' fun _ : Fin n => Set.finite_Icc (-N) N).subset
  intro k hk
  simp only [Set.mem_ofPred_eq] at hk
  change ∀ i : Fin n, k i ∈ Set.Icc (-N) N
  intro i
  rcases hk with ⟨x, hxC, hxK⟩
  have hshift : ‖latticeShift ℓ k‖ ≤ ‖x‖ + ‖x + latticeShift ℓ k‖ := by
    have hEq : latticeShift ℓ k = (x + latticeShift ℓ k) - x := by abel
    calc
      ‖latticeShift ℓ k‖ = ‖(x + latticeShift ℓ k) - x‖ := congrArg norm hEq
      _ ≤ ‖x + latticeShift ℓ k‖ + ‖x‖ := norm_sub_le _ _
      _ = ‖x‖ + ‖x + latticeShift ℓ k‖ := by ring
  have hi : |(latticeShift ℓ k) i| ≤ ‖latticeShift ℓ k‖ := by
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm _ _
  have hmul : |(k i : ℝ)| * ℓ ≤ B := by
    calc
      |(k i : ℝ)| * ℓ = |(k i : ℝ) * ℓ| := by rw [abs_mul, abs_of_pos hℓ]
      _ = |(latticeShift ℓ k) i| := by rfl
      _ ≤ ‖latticeShift ℓ k‖ := hi
      _ ≤ ‖x‖ + ‖x + latticeShift ℓ k‖ := hshift
      _ ≤ |RC| + |RK| := by
        gcongr
        · exact (hRC x hxC).trans (le_abs_self RC)
        · exact (hRK (x + latticeShift ℓ k) hxK).trans (le_abs_self RK)
      _ ≤ B := by dsimp [B]; linarith
  have hdiv : |(k i : ℝ)| ≤ B / ℓ := (le_div_iff₀ hℓ).2 hmul
  have hceil : B / ℓ ≤ (N : ℝ) := by
    exact_mod_cast (Int.le_ceil (B / ℓ))
  rcases abs_le.mp hdiv with ⟨hlo, hhi⟩
  constructor
  · have hlo' : (-(N : ℤ) : ℝ) ≤ (k i : ℝ) := by
      linarith
    exact_mod_cast hlo'
  · exact_mod_cast hhi.trans hceil

private theorem periodize_eq_cover_tsum {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)]
    (f : Space n × ℝ → ℝ) (x : Space n) (t : ℝ) :
    periodize ℓ f (quotient ℓ x, t) =
      ∑' k : Fin n → ℤ, f (x + latticeShift ℓ k, t) := by
  classical
  have hq := quotient_chartRep ℓ (quotient ℓ x)
  obtain ⟨j, hj⟩ := (quotient_eq_iff_latticeShift ℓ _ _).1 hq
  unfold periodize
  rw [hj]
  calc
    ∑' k : Fin n → ℤ, f (x + latticeShift ℓ j + latticeShift ℓ k, t) =
        ∑' k : Fin n → ℤ, f (x + latticeShift ℓ (j + k), t) := by
      apply tsum_congr
      intro k
      congr 1
      congr 1
      ext i
      simp [latticeShift]
      ring
    _ = ∑' k : Fin n → ℤ, f (x + latticeShift ℓ k, t) := by
      simpa using (Equiv.addLeft j).tsum_eq
        (fun k : Fin n → ℤ => f (x + latticeShift ℓ k, t))

private theorem periodize_eq_finite_on_compact {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)]
    {f : Space n × ℝ → ℝ} {K : Set (Space n)}
    (hzero : ∀ x t, x ∉ K → f (x, t) = 0) (C : Set (Space n))
    (S : Finset (Fin n → ℤ))
    (hS : ∀ k, k ∈ S ↔ ∃ y ∈ C, y + latticeShift ℓ k ∈ K)
    (x : Space n) (hx : x ∈ C) (t : ℝ) :
    periodize ℓ f (quotient ℓ x, t) =
      ∑ k ∈ S, f (x + latticeShift ℓ k, t) := by
  classical
  calc
    periodize ℓ f (quotient ℓ x, t) =
        ∑' k : Fin n → ℤ, f (x + latticeShift ℓ k, t) :=
      periodize_eq_cover_tsum f x t
    _ = ∑ k ∈ S, f (x + latticeShift ℓ k, t) :=
      tsum_eq_sum (s := S) (fun k hk => by
        have hnot : x + latticeShift ℓ k ∉ K := by
          intro hxK
          exact hk ((hS k).2 ⟨x, hx, hxK⟩)
        exact hzero (x + latticeShift ℓ k) t hnot)

private theorem fderiv_eq_zero_outside_compact_support {n : ℕ}
    {f : Space n × ℝ → ℝ} {K : Set (Space n)} (hK : IsCompact K)
    (hzero : ∀ x t, x ∉ K → f (x, t) = 0) (x : Space n) (t : ℝ)
    (hx : x ∉ K) (v : Space n × ℝ) :
    fderiv ℝ f (x, t) v = 0 := by
  have hopen : IsOpen (Kᶜ ×ˢ (Set.univ : Set ℝ)) := hK.isClosed.isOpen_compl.prod isOpen_univ
  have hmem : (x, t) ∈ Kᶜ ×ˢ (Set.univ : Set ℝ) := ⟨hx, mem_univ _⟩
  have hEq : f =ᶠ[𝓝 (x, t)] fun _ : Space n × ℝ => 0 := by
    filter_upwards [hopen.mem_nhds hmem] with z hz
    exact hzero z.1 z.2 hz.1
  rw [hEq.fderiv_eq]
  simp

private theorem contDiff_shifted_finite_sum {n : ℕ} {ℓ : ℝ}
    {f : Space n × ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (S : Finset (Fin n → ℤ)) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun z : Space n × ℝ => ∑ k ∈ S, f (z.1 + latticeShift ℓ k, z.2)) := by
  classical
  apply ContDiff.sum
  intro k hk
  have harg : ContDiff ℝ (⊤ : ℕ∞)
      (fun z : Space n × ℝ => (z.1 + latticeShift ℓ k, z.2)) := by fun_prop
  exact hf.comp harg

private theorem fderiv_shifted_finite_sum {n : ℕ} {ℓ : ℝ}
    {f : Space n × ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (S : Finset (Fin n → ℤ)) (x : Space n) (t : ℝ) (i : Fin n) :
    fderiv ℝ (fun z : Space n × ℝ => ∑ k ∈ S,
      f (z.1 + latticeShift ℓ k, z.2)) (x, t) (basisVec i, 0) =
      ∑ k ∈ S, fderiv ℝ f (x + latticeShift ℓ k, t) (basisVec i, 0) := by
  classical
  rw [fderiv_fun_sum]
  · rw [sum_apply]
    apply Finset.sum_congr rfl
    intro k hk
    have hterm : (fun z : Space n × ℝ => f (z.1 + latticeShift ℓ k, z.2)) =
        fun z => f (z + (latticeShift ℓ k, (0 : ℝ))) := by
      funext z
      simp [Prod.add_def]
    rw [hterm, fderiv_comp_add_right]
    simp [Prod.add_def]
  · intro k hk
    have harg : ContDiff ℝ (⊤ : ℕ∞)
        (fun z : Space n × ℝ => (z.1 + latticeShift ℓ k, z.2)) := by fun_prop
    exact ((hf.comp harg).differentiable (by simp)) (x, t)

private theorem fderiv_slice_apply {n : ℕ} (g : Space n × ℝ → ℝ)
    (x : Space n) (t : ℝ) (v : Space n) (hg : DifferentiableAt ℝ g (x, t)) :
    fderiv ℝ (fun y : Space n => g (y, t)) x v = fderiv ℝ g (x, t) (v, 0) := by
  have hsection : HasFDerivAt (fun y : Space n => (y, t))
      (ContinuousLinearMap.inl ℝ (Space n) ℝ) x := hasFDerivAt_prodMk_left x t
  have hcomp := hg.hasFDerivAt.comp x hsection
  have hder := congrArg (fun L : Space n →L[ℝ] ℝ => L v) hcomp.fderiv
  have hfun : (fun y : Space n => g (y, t)) = g ∘ (fun y => (y, t)) := rfl
  rw [hfun]
  simpa [Function.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply] using hder

private theorem periodize_lift_fderiv_on_compact {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)]
    {f : Space n × ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {K C : Set (Space n)} (hK : IsCompact K)
    (hzero : ∀ x t, x ∉ K → f (x, t) = 0)
    (S : Finset (Fin n → ℤ))
    (hS : ∀ k, k ∈ S ↔ ∃ y ∈ C, y + latticeShift ℓ k ∈ K)
    (x : Space n) (hx : x ∈ C) (hball : Metric.closedBall x 1 ⊆ C)
    (t : ℝ) (i : Fin n) :
    fderiv ℝ (fun z : Space n × ℝ => periodize ℓ f (quotient ℓ z.1, z.2))
        (x, t) (basisVec i, 0) =
      ∑' k : Fin n → ℤ,
        fderiv ℝ f (x + latticeShift ℓ k, t) (basisVec i, 0) := by
  classical
  let F : Space n × ℝ → ℝ :=
    fun z => ∑ k ∈ S, f (z.1 + latticeShift ℓ k, z.2)
  have hEq : (fun z : Space n × ℝ => periodize ℓ f (quotient ℓ z.1, z.2)) =ᶠ[𝓝 (x, t)] F := by
    have hopen : IsOpen (Metric.ball x 1 ×ˢ (Set.univ : Set ℝ)) :=
      Metric.isOpen_ball.prod isOpen_univ
    have hmem : (x, t) ∈ Metric.ball x 1 ×ˢ (Set.univ : Set ℝ) :=
      ⟨Metric.mem_ball_self (by norm_num), mem_univ _⟩
    filter_upwards [hopen.mem_nhds hmem] with z hz
    have hzC : z.1 ∈ C := hball (Metric.mem_closedBall.mpr hz.1.le)
    simpa [F] using periodize_eq_finite_on_compact hzero C S hS z.1 hzC z.2
  have hderEq := congrArg (fun L : (Space n × ℝ) →L[ℝ] ℝ => L (basisVec i, 0))
    hEq.fderiv_eq
  have hfiniteDeriv := fderiv_shifted_finite_sum (ℓ := ℓ) hf S x t i
  calc
    fderiv ℝ (fun z : Space n × ℝ => periodize ℓ f (quotient ℓ z.1, z.2))
        (x, t) (basisVec i, 0) =
      ∑ k ∈ S, fderiv ℝ f (x + latticeShift ℓ k, t) (basisVec i, 0) := by
        simpa [F] using hderEq.trans hfiniteDeriv
    _ = ∑' k : Fin n → ℤ,
        fderiv ℝ f (x + latticeShift ℓ k, t) (basisVec i, 0) := by
      symm
      apply tsum_eq_sum
      intro k hk
      have hnot : x + latticeShift ℓ k ∉ K := by
        intro hxK
        exact hk ((hS k).2 ⟨x, hx, hxK⟩)
      exact fderiv_eq_zero_outside_compact_support hK hzero
        (x + latticeShift ℓ k) t hnot (basisVec i, 0)

theorem periodize_lift_smooth {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)]
    {f : Space n × ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {K : Set (Space n)} (hK : IsCompact K) (hzero : ∀ x t, x ∉ K → f (x, t) = 0) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : Space n × ℝ => periodize ℓ f (quotient ℓ z.1, z.2)) ∧
    ∀ x t i, periodicGradient ℓ (fun z => periodize ℓ f (z, t)) (quotient ℓ x) i =
      ∑' k : Fin n → ℤ, fderiv ℝ f (x + latticeShift ℓ k, t) (basisVec i, 0) := by
  classical
  have hG : ContDiff ℝ (⊤ : ℕ∞)
      (fun z : Space n × ℝ => periodize ℓ f (quotient ℓ z.1, z.2)) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    let C : Set (Space n) := Metric.closedBall z.1 1
    have hC : IsCompact C := by simpa [C] using isCompact_closedBall z.1 (1 : ℝ)
    let S := (finite_lattice_shifts (ℓ := ℓ) Fact.out hC hK).toFinset
    have hS (k : Fin n → ℤ) : k ∈ S ↔ ∃ y ∈ C, y + latticeShift ℓ k ∈ K := by
      simp [S, Set.Finite.mem_toFinset]
    have hfinite := contDiff_shifted_finite_sum (ℓ := ℓ) hf S
    have hopen : IsOpen (Metric.ball z.1 1 ×ˢ (Set.univ : Set ℝ)) :=
      Metric.isOpen_ball.prod isOpen_univ
    have hmem : (z.1, z.2) ∈ Metric.ball z.1 1 ×ˢ (Set.univ : Set ℝ) :=
      ⟨Metric.mem_ball_self (by norm_num), mem_univ _⟩
    have hEq : (fun w : Space n × ℝ => periodize ℓ f (quotient ℓ w.1, w.2)) =ᶠ[𝓝 z]
        (fun w => ∑ k ∈ S, f (w.1 + latticeShift ℓ k, w.2)) := by
      filter_upwards [hopen.mem_nhds hmem] with w hw
      have hwC : w.1 ∈ C := by
        change w.1 ∈ Metric.closedBall z.1 1
        exact Metric.mem_closedBall.mpr hw.1.le
      exact periodize_eq_finite_on_compact hzero C S hS w.1 hwC w.2
    exact hfinite.contDiffAt.congr_of_eventuallyEq hEq
  refine ⟨hG, ?_⟩
  intro x t i
  let C : Set (Space n) := Metric.closedBall x 1
  have hC : IsCompact C := by simpa [C] using isCompact_closedBall x (1 : ℝ)
  let S := (finite_lattice_shifts (ℓ := ℓ) Fact.out hC hK).toFinset
  have hS (k : Fin n → ℤ) : k ∈ S ↔ ∃ y ∈ C, y + latticeShift ℓ k ∈ K := by
    simp [S, Set.Finite.mem_toFinset]
  have hxC : x ∈ C := by simp [C, Metric.mem_closedBall]
  have hball : Metric.closedBall x 1 ⊆ C := by rfl
  have hder := periodize_lift_fderiv_on_compact hf hK hzero S hS x hxC hball t i
  let u : FlatTorus n ℓ → ℝ := fun z => periodize ℓ f (z, t)
  have hsection : ContDiff ℝ (⊤ : ℕ∞) (fun y : Space n => (y, t)) := by fun_prop
  have hu : ContDiff ℝ (⊤ : ℕ∞) (u ∘ quotient ℓ) := by
    simpa [u, Function.comp_def] using hG.comp hsection
  have hgrad := periodicGradient_pullback (u := u) hu x
  have hslice := fderiv_slice_apply
    (fun z : Space n × ℝ => periodize ℓ f (quotient ℓ z.1, z.2)) x t
    (basisVec i) ((hG.differentiable (by simp)) (x, t))
  calc
    periodicGradient ℓ u (quotient ℓ x) i =
        fderiv ℝ (u ∘ quotient ℓ) x (basisVec i) := by
      simpa [u, HilbertVec.ofVec] using congrArg (fun g : HilbertVec n => g i) hgrad
    _ = fderiv ℝ (fun z : Space n × ℝ => periodize ℓ f (quotient ℓ z.1, z.2))
          (x, t) (basisVec i, 0) := hslice
    _ = ∑' k : Fin n → ℤ,
          fderiv ℝ f (x + latticeShift ℓ k, t) (basisVec i, 0) := hder

private theorem latticeShift_eq_zero_of_mem_cube {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)]
    (c x : Space n) (k : Fin n → ℤ) (hx : x ∈ cube ℓ c)
    (hy : x + latticeShift ℓ k ∈ cube ℓ c) : k = 0 := by
  have hq : quotient ℓ (x + latticeShift ℓ k) = quotient ℓ x :=
    quotient_add_latticeShift ℓ x k
  have hxy : x + latticeShift ℓ k = x := by
    let x₁ : cube ℓ c := ⟨x + latticeShift ℓ k, hy⟩
    let x₀ : cube ℓ c := ⟨x, hx⟩
    have hq' : quotient ℓ x₁.1 = quotient ℓ x₀.1 := by
      simpa [x₁, x₀] using hq
    have h := (quotient_openEmbedding_cube ℓ c).injective hq'
    exact congrArg Subtype.val h
  have hshift : latticeShift ℓ k = 0 := by
    have h := congrArg (fun y : Space n => y - x) hxy
    simpa using h
  ext i
  have hmul : (k i : ℝ) * ℓ = 0 := by
    simpa [latticeShift] using congrFun hshift i
  have hi : (k i : ℝ) = 0 := (mul_eq_zero.mp hmul).resolve_right (ne_of_gt Fact.out)
  exact_mod_cast hi

theorem periodize_local {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)] (c : Space n)
    {f : Space n × ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {K U : Set (Space n)} (hK : IsCompact K) (hKU : K ⊆ U) (hU : U ⊆ cube ℓ c)
    (hzero : ∀ x t, x ∉ K → f (x, t) = 0) :
    (∀ x ∈ cube ℓ c, ∀ t, periodize ℓ f (quotient ℓ x, t) = f (x, t)) ∧
    (∀ x ∈ cube ℓ c, ∀ t, periodicGradient ℓ (fun z => periodize ℓ f (z, t))
      (quotient ℓ x) =
        HilbertVec.ofVec (fun i => fderiv ℝ f (x, t) (basisVec i, 0))) ∧
    (∀ z ∉ quotient ℓ '' U, ∀ t, periodize ℓ f (z, t) = 0 ∧
      periodicGradient ℓ (fun w => periodize ℓ f (w, t)) z = 0) := by
  classical
  have hperiodize := periodize_lift_smooth (ℓ := ℓ) hf hK hzero
  have hshift0 : latticeShift ℓ (0 : Fin n → ℤ) = 0 := by
    ext i
    simp [latticeShift]
  constructor
  · intro x hx t
    calc
      periodize ℓ f (quotient ℓ x, t) =
          ∑' k : Fin n → ℤ, f (x + latticeShift ℓ k, t) :=
        periodize_eq_cover_tsum f x t
      _ = f (x, t) := by
        rw [tsum_eq_single (0 : Fin n → ℤ)]
        · simpa [hshift0]
        · intro k hk
          have hnot : x + latticeShift ℓ k ∉ K := by
            intro hxK
            have hkzero := latticeShift_eq_zero_of_mem_cube c x k hx
              (hU (hKU hxK))
            exact hk hkzero
          exact hzero (x + latticeShift ℓ k) t hnot
  constructor
  · intro x hx t
    ext i
    rw [hperiodize.2 x t i]
    rw [tsum_eq_single (0 : Fin n → ℤ)]
    · simpa [hshift0]
    · intro k hk
      have hnot : x + latticeShift ℓ k ∉ K := by
        intro hxK
        have hkzero := latticeShift_eq_zero_of_mem_cube c x k hx
          (hU (hKU hxK))
        exact hk hkzero
      exact fderiv_eq_zero_outside_compact_support hK hzero
        (x + latticeShift ℓ k) t hnot (basisVec i, 0)
  · intro z hz t
    constructor
    · unfold periodize
      rw [tsum_eq_single (0 : Fin n → ℤ)]
      · have hnot : chartRep ℓ z + latticeShift ℓ 0 ∉ K := by
          intro hk
          have hzU : z ∈ quotient ℓ '' U := by
            refine ⟨chartRep ℓ z + latticeShift ℓ 0, hKU hk, ?_⟩
            rw [quotient_add_latticeShift, quotient_chartRep]
          exact (hz hzU).elim
        exact hzero (chartRep ℓ z + latticeShift ℓ 0) t hnot
      · intro k hk
        have hnot : chartRep ℓ z + latticeShift ℓ k ∉ K := by
          intro hKk
          have hzU : z ∈ quotient ℓ '' U := by
            refine ⟨chartRep ℓ z + latticeShift ℓ k, hKU hKk, ?_⟩
            rw [quotient_add_latticeShift, quotient_chartRep]
          exact (hz hzU).elim
        exact hzero (chartRep ℓ z + latticeShift ℓ k) t hnot
    · ext i
      have hgrad := hperiodize.2 (chartRep ℓ z) t i
      have hgrad' : periodicGradient ℓ (fun w => periodize ℓ f (w, t)) z i =
          ∑' k : Fin n → ℤ,
            fderiv ℝ f (chartRep ℓ z + latticeShift ℓ k, t) (basisVec i, 0) := by
        change (periodicGradient ℓ (fun w => periodize ℓ f (w, t)) z).ofLp i = _
        simpa only [quotient_chartRep] using hgrad
      rw [hgrad']
      rw [tsum_eq_single (0 : Fin n → ℤ)]
      · have hnot : chartRep ℓ z + latticeShift ℓ 0 ∉ K := by
          intro hk
          have hzU : z ∈ quotient ℓ '' U := by
            refine ⟨chartRep ℓ z + latticeShift ℓ 0, hKU hk, ?_⟩
            rw [quotient_add_latticeShift, quotient_chartRep]
          exact (hz hzU).elim
        exact fderiv_eq_zero_outside_compact_support hK hzero
          (chartRep ℓ z + latticeShift ℓ 0) t hnot (basisVec i, 0)
      · intro k hk
        have hnot : chartRep ℓ z + latticeShift ℓ k ∉ K := by
          intro hKk
          have hzU : z ∈ quotient ℓ '' U := by
            refine ⟨chartRep ℓ z + latticeShift ℓ k, hKU hKk, ?_⟩
            rw [quotient_add_latticeShift, quotient_chartRep]
          exact (hz hzU).elim
        exact fderiv_eq_zero_outside_compact_support hK hzero
          (chartRep ℓ z + latticeShift ℓ k) t hnot (basisVec i, 0)

end PParabolic.FunctionSpaces.Internal.Periodic
