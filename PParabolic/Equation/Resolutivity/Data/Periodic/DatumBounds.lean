/- ----------------------------------------------------------------------------
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-----------------------------------------------------------------------------/

module

public import PParabolic.Equation.Resolutivity.Data.Periodic.SlabRepresentative
public import PParabolic.FunctionSpaces.Sobolev.Periodic.LocalDatum
public import PParabolic.FunctionSpaces.Sobolev.Periodic.MetricHaar
import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

open MeasureTheory Set Topology
open scoped ENNReal Topology

noncomputable section

namespace PParabolic.Equation.Internal.Resolutivity.Periodic

open PParabolic.FunctionSpaces.Internal.Periodic

private def datumClosedCell {n : ℕ} (ℓ : ℝ) : Set (Space n) :=
  Set.univ.pi (fun _ : Fin n => Icc (-ℓ / 2) (ℓ / 2))

private theorem chartRep_mem_datumClosedCell {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)]
    (z : FlatTorus n ℓ) : chartRep ℓ z ∈ datumClosedCell ℓ := by
  intro i _
  have hℓ : 0 < ℓ := Fact.out
  have hi := (AddCircle.equivIoc ℓ (-(ℓ / 2)) (z i)).2
  have hi' : chartRep ℓ z i ∈ Ioc (-(ℓ / 2)) (-(ℓ / 2) + ℓ) := by
    exact hi
  have hupper : -(ℓ / 2) + ℓ = ℓ / 2 := by ring
  rw [hupper] at hi'
  constructor
  · have heq : -(ℓ / 2) = -ℓ / 2 := by ring
    calc
      -ℓ / 2 = -(ℓ / 2) := heq.symm
      _ ≤ chartRep ℓ z i := le_of_lt hi'.1
  · exact hi'.2

private theorem quotient_add_latticeShift' {n : ℕ} (ℓ : ℝ) (x : Space n)
    (k : Fin n → ℤ) : quotient ℓ (x + latticeShift ℓ k) = quotient ℓ x := by
  exact (quotient_eq_iff_latticeShift ℓ _ _).2 ⟨k, rfl⟩

private theorem chartRep_lattice_decomp {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)]
    (x : Space n) :
    ∃ k : Fin n → ℤ, x = chartRep ℓ (quotient ℓ x) + latticeShift ℓ k := by
  obtain ⟨k, hk⟩ :=
    (quotient_eq_iff_latticeShift ℓ (chartRep ℓ (quotient ℓ x)) x).1
      (quotient_chartRep ℓ (quotient ℓ x))
  refine ⟨-k, ?_⟩
  funext i
  have hi := congrFun hk i
  simp only [latticeShift, Pi.add_apply] at hi ⊢
  rw [hi]
  simp

set_option maxHeartbeats 800000 in
theorem smooth_torus_datum_bounds {n : ℕ} {ℓ T : ℝ} [Fact (0 < ℓ)] (p : Exponent)
    (G₀ : FlatTorus n ℓ × ℝ → ℝ)
    (hsm : ContDiff ℝ (⊤ : ℕ∞) (fun z : Space n × ℝ => G₀ (quotient ℓ z.1,z.2))) :
    let G : FlatTorus n ℓ × Icc (0 : ℝ) T → ℝ := fun z => G₀ (z.1,z.2)
    ∃ M Lx Lt B : ℝ, 0 ≤ M ∧ 0 ≤ Lx ∧ 0 ≤ Lt ∧ 0 ≤ B ∧
      Continuous G ∧
      (∀ t, ContDiff ℝ (⊤ : ℕ∞) (fun x : Space n => G (quotient ℓ x,t))) ∧
      (∀ z, |G z| ≤ M) ∧
      (∀ t z w, dist (G (z,t)) (G (w,t)) ≤ Lx * dist z w) ∧
      (∀ z s t, dist (G (z,s)) (G (z,t)) ≤ Lt * dist s t) ∧
      (∀ t : Icc (0 : ℝ) T, (∫ z, ‖periodicGradient ℓ (fun w => G (w,t)) z‖ ^ p.val
        ∂torusVolume n ℓ) ≤ B) := by
  classical
  let F : Space n × ℝ → ℝ := fun z => G₀ (quotient ℓ z.1,z.2)
  let Gbase : FlatTorus n ℓ × Icc (0 : ℝ) T → ℝ := fun z => G₀ (z.1,z.2.val)
  let C : Set (Space n × ℝ) := datumClosedCell ℓ ×ˢ Icc (0 : ℝ) T
  have hcellCompact : IsCompact (datumClosedCell (n := n) ℓ) := by
    dsimp [datumClosedCell]
    exact isCompact_univ_pi fun _ => isCompact_Icc
  have hCcompact : IsCompact C := by
    dsimp [C]
    exact hcellCompact.prod isCompact_Icc
  have hFcont : Continuous F := hsm.continuous
  obtain ⟨CM, hCM⟩ := hCcompact.exists_bound_of_continuousOn hFcont.continuousOn
  let M : ℝ := max CM 0
  have hMnonneg : 0 ≤ M := by simp [M]
  have hMcell (x : Space n) (t : Icc (0 : ℝ) T)
      (hx : x ∈ datumClosedCell ℓ) : |F (x,t.val)| ≤ M := by
    have h := hCM (x,t.val) ⟨hx,t.property⟩
    dsimp [M]
    have habs : |F (x,t.val)| ≤ CM := by simpa [Real.norm_eq_abs] using h
    exact habs.trans (le_max_left _ _)
  have hFperiod (x : Space n) (k : Fin n → ℤ) (t : ℝ) :
      F (x + latticeShift ℓ k,t) = F (x,t) := by
    change G₀ (quotient ℓ (x + latticeShift ℓ k),t) = G₀ (quotient ℓ x,t)
    rw [quotient_add_latticeShift']
  have hMglobal (z : FlatTorus n ℓ × Icc (0 : ℝ) T) : |G₀ (z.1,z.2.val)| ≤ M := by
    have hx0 : chartRep ℓ z.1 ∈ datumClosedCell ℓ :=
      chartRep_mem_datumClosedCell z.1
    have hq : quotient ℓ (chartRep ℓ z.1) = z.1 := quotient_chartRep ℓ z.1
    have h := hMcell (chartRep ℓ z.1) z.2 hx0
    simpa [F, hq] using h
  have hderivCont : Continuous (fun z : Space n × ℝ => fderiv ℝ F z) :=
    hsm.continuous_fderiv (by norm_num)
  obtain ⟨CD, hCD⟩ := hCcompact.exists_bound_of_continuousOn hderivCont.norm.continuousOn
  let D : ℝ := max CD 0
  have hDnonneg : 0 ≤ D := by simp [D]
  have hDcell (x : Space n) (t : Icc (0 : ℝ) T)
      (hx : x ∈ datumClosedCell ℓ) : ‖fderiv ℝ F (x,t.val)‖ ≤ D := by
    have h := hCD (x,t.val) ⟨hx,t.property⟩
    dsimp [D]
    have h' : ‖fderiv ℝ F (x,t.val)‖ ≤ CD := by simpa using h
    exact h'.trans (le_max_left _ _)
  have hDperiod (z : Space n × ℝ) (k : Fin n → ℤ) :
      fderiv ℝ F (z + (latticeShift ℓ k,0)) = fderiv ℝ F z := by
    have hfun : (fun y : Space n × ℝ => F (y + (latticeShift ℓ k,0))) = F := by
      funext y
      change F (y.1 + latticeShift ℓ k,y.2 + 0) = F (y.1,y.2)
      simpa using hFperiod y.1 k y.2
    have h := congrArg (fun g : Space n × ℝ → ℝ => fderiv ℝ g z) hfun
    simpa only [fderiv_comp_add_right] using h
  have hDglobal (x : Space n) (t : Icc (0 : ℝ) T) :
      ‖fderiv ℝ F (x,t.val)‖ ≤ D := by
    obtain ⟨k,hk⟩ := chartRep_lattice_decomp (ℓ := ℓ) x
    let x₀ := chartRep ℓ (quotient ℓ x)
    have hdecomp : x = x₀ + latticeShift ℓ k := by simpa [x₀] using hk
    have htrans : (x,t.val) = (x₀,t.val) + (latticeShift ℓ k,0) := by
      simp [hdecomp]
    rw [htrans, hDperiod]
    apply hDcell x₀ t
    exact chartRep_mem_datumClosedCell (quotient ℓ x)
  have hFderiv (x : Space n × ℝ) : DifferentiableAt ℝ F x :=
    hsm.differentiable (by norm_num) x
  have hslice (t : Icc (0 : ℝ) T) :
      Continuous (fun z : FlatTorus n ℓ => G₀ (z,t.val)) := by
    apply continuous_of_continuous_quotient_lift
    have hmap : Continuous (fun x : Space n => (x,t.val)) :=
      continuous_id.prodMk (continuous_const : Continuous (fun _ : Space n => t.val))
    have h := hFcont.comp hmap
    simpa [F, Function.comp_def] using h
  have hsmSlice (t : Icc (0 : ℝ) T) : ContDiff ℝ (⊤ : ℕ∞)
      (fun x : Space n => G₀ (quotient ℓ x,t.val)) := by
    have hmap : ContDiff ℝ (⊤ : ℕ∞) (fun x : Space n => (x,t.val)) :=
      contDiff_id.prodMk (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : Space n => t.val))
    simpa [F, Function.comp_def] using hsm.comp hmap
  have hspatial (t : Icc (0 : ℝ) T) (z w : FlatTorus n ℓ) :
      dist (G₀ (z,t.val)) (G₀ (w,t.val)) ≤ D * dist z w := by
    let S : Set (Space n × ℝ) := Set.univ ×ˢ ({t.val} : Set ℝ)
    have hconv : Convex ℝ S := by
      dsimp [S]
      exact (convex_univ : Convex ℝ (Set.univ : Set (Space n))).prod
        (convex_singleton (t.val : ℝ))
    have hbound (y : Space n × ℝ) (hy : y ∈ S) : ‖fderiv ℝ F y‖ ≤ D := by
      have hyt : y.2 = t.val := by simpa [S] using hy
      have hyEq : y = (y.1,t.val) := Prod.ext rfl hyt
      rw [hyEq]
      exact hDglobal y.1 t
    let ha := chartRep ℓ w
    let hd := chartRep ℓ (z - w)
    have hstart : (ha,t.val) ∈ S := by simp [S]
    have hend : (ha + hd,t.val) ∈ S := by simp [S]
    have hmv := hconv.norm_image_sub_le_of_norm_fderiv_le (f := F)
      (fun y _ => hFderiv y) hbound hstart hend
    have hqadd : quotient ℓ (ha + hd) = z := by
      have h₁ : quotient ℓ (ha + hd) = quotient ℓ ha + quotient ℓ hd := by
        funext i
        simp [quotient, AddCircle.coe_add]
      have hqha : quotient ℓ ha = w := by
        simpa [ha] using quotient_chartRep ℓ w
      have hqhd : quotient ℓ hd = z - w := by
        simpa [hd] using quotient_chartRep ℓ (z - w)
      rw [h₁, hqha, hqhd]
      abel
    have hqha : quotient ℓ ha = w := by simpa [ha] using quotient_chartRep ℓ w
    have hnormd : ‖hd‖ = dist z w := by
      change ‖chartRep ℓ (z - w)‖ = dist z w
      rw [chartRep_norm_eq_dist]
      simp [dist_eq_norm, sub_eq_add_neg, add_comm]
    have hpairnorm : ‖(ha + hd,t.val) - (ha,t.val)‖ = dist z w := by
      simp [Prod.sub_def, hnormd]
    have hvalA : F (ha,t.val) = G₀ (w,t.val) := by simp [F, hqha]
    have hvalB : F (ha + hd,t.val) = G₀ (z,t.val) := by simp [F, hqadd]
    have habs : |G₀ (z,t.val) - G₀ (w,t.val)| ≤ D * dist z w := by
      calc
        |G₀ (z,t.val) - G₀ (w,t.val)| = ‖F (ha + hd,t.val) - F (ha,t.val)‖ := by
          rw [hvalB, hvalA, Real.norm_eq_abs]
        _ ≤ D * dist z w := by
          calc
            _ ≤ D * ‖(ha + hd,t.val) - (ha,t.val)‖ := hmv
            _ = D * dist z w := congrArg (fun r : ℝ => D * r) hpairnorm
    simpa [Real.dist_eq] using habs
  have htemporal (z : FlatTorus n ℓ) (s t : Icc (0 : ℝ) T) :
      dist (G₀ (z,s.val)) (G₀ (z,t.val)) ≤ D * dist s t := by
    let a := min s.val t.val
    let b := max s.val t.val
    let S : Set (Space n × ℝ) := ({chartRep ℓ z} : Set (Space n)) ×ˢ Icc a b
    have hconv : Convex ℝ S := by
      dsimp [S]
      exact (convex_singleton (chartRep ℓ z)).prod (convex_Icc a b)
    have ha0 : 0 ≤ a := le_min s.property.1 t.property.1
    have hbT : b ≤ T := max_le s.property.2 t.property.2
    have hbound (y : Space n × ℝ) (hy : y ∈ S) : ‖fderiv ℝ F y‖ ≤ D := by
      rcases y with ⟨x,τ⟩
      have hx : x = chartRep ℓ z := by simpa [S] using hy.1
      have hτ : τ ∈ Icc a b := by simpa [S] using hy.2
      subst x
      exact hDglobal (chartRep ℓ z) ⟨τ, ⟨ha0.trans hτ.1,hτ.2.trans hbT⟩⟩
    have hs : s.val ∈ Icc a b := ⟨min_le_left _ _, le_max_left _ _⟩
    have ht : t.val ∈ Icc a b := ⟨min_le_right _ _, le_max_right _ _⟩
    have hsS : (chartRep ℓ z,s.val) ∈ S := by simp [S, hs]
    have htS : (chartRep ℓ z,t.val) ∈ S := by simp [S, ht]
    have hmv := hconv.norm_image_sub_le_of_norm_fderiv_le (f := F)
      (fun y _ => hFderiv y) hbound hsS htS
    have hq : quotient ℓ (chartRep ℓ z) = z := quotient_chartRep ℓ z
    have hvalS : F (chartRep ℓ z,s.val) = G₀ (z,s.val) := by simp [F,hq]
    have hvalT : F (chartRep ℓ z,t.val) = G₀ (z,t.val) := by simp [F,hq]
    have hnorm : ‖(chartRep ℓ z,t.val) - (chartRep ℓ z,s.val)‖ = dist s t := by
      simp [Prod.sub_def, Prod.norm_def, Real.norm_eq_abs, Subtype.dist_eq,
        Real.dist_eq, abs_sub_comm]
    have habs : |G₀ (z,s.val) - G₀ (z,t.val)| ≤ D * dist s t := by
      calc
        |G₀ (z,s.val) - G₀ (z,t.val)| =
            ‖F (chartRep ℓ z,t.val) - F (chartRep ℓ z,s.val)‖ := by
          rw [hvalT, hvalS, Real.norm_eq_abs, abs_sub_comm]
        _ ≤ D * dist s t := by
          calc
            _ ≤ D * ‖(chartRep ℓ z,t.val) - (chartRep ℓ z,s.val)‖ := hmv
            _ = D * dist s t := congrArg (fun r : ℝ => D * r) hnorm
    simpa [Real.dist_eq] using habs
  let q : Icc (0 : ℝ) T → BoundedContinuousFunction (FlatTorus n ℓ) ℝ := fun t =>
    BoundedContinuousFunction.mkOfCompact ⟨fun z => G₀ (z,t.val), hslice t⟩
  have hqDist (s t : Icc (0 : ℝ) T) : dist (q s) (q t) ≤ D * dist s t := by
    apply (BoundedContinuousFunction.dist_le (mul_nonneg hDnonneg dist_nonneg)).2
    intro z
    simpa [q] using htemporal z s t
  have hqContinuous : Continuous q := by
    apply Metric.continuous_iff.mpr
    intro t ε hε
    by_cases hDpos : 0 < D
    · refine ⟨ε / D, div_pos hε hDpos, fun s hs => ?_⟩
      exact (hqDist s t).trans_lt (by
        calc
          D * dist s t < D * (ε / D) := mul_lt_mul_of_pos_left hs hDpos
          _ = ε := by field_simp [ne_of_gt hDpos])
    · have hDzero : D = 0 := le_antisymm (le_of_not_gt hDpos) hDnonneg
      refine ⟨1, zero_lt_one, fun s hs => ?_⟩
      have hzero : dist (q s) (q t) = 0 := by
        have h := hqDist s t
        rw [hDzero, zero_mul] at h
        exact le_antisymm h dist_nonneg
      rw [hzero]
      exact hε
  let Gfun : FlatTorus n ℓ × Icc (0 : ℝ) T → ℝ := fun z => q z.2 z.1
  have hGcont : Continuous Gfun := by
    exact ContinuousEval.continuous_eval.comp
      ((hqContinuous.comp continuous_snd).prodMk continuous_fst)
  have hGfun : Gfun = Gbase := by
    funext z
    simp [Gfun, q, Gbase]
  let K : ℝ := ‖PParabolic.HilbertVec.ofVecL n‖ * D
  have hKnonneg : 0 ≤ K := mul_nonneg (norm_nonneg _) hDnonneg
  have hcoord (z : FlatTorus n ℓ) (t : Icc (0 : ℝ) T) (i : Fin n) :
      |fderiv ℝ F (chartRep ℓ z,t.val)
        (PParabolic.FunctionSpaces.Internal.basisVec i,(0 : ℝ))| ≤ D := by
    have hbasis : ‖PParabolic.FunctionSpaces.Internal.basisVec i‖ = 1 := by
      apply le_antisymm
      · apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).2
        intro j
        by_cases hj : j = i
        · subst j
          simp [PParabolic.FunctionSpaces.Internal.basisVec, Real.norm_eq_abs]
        · simp [PParabolic.FunctionSpaces.Internal.basisVec, Real.norm_eq_abs, hj]
      · have h := norm_le_pi_norm (PParabolic.FunctionSpaces.Internal.basisVec i) i
        change ‖PParabolic.FunctionSpaces.Internal.basisVec i i‖ ≤
          ‖PParabolic.FunctionSpaces.Internal.basisVec i‖ at h
        simpa [PParabolic.FunctionSpaces.Internal.basisVec, Real.norm_eq_abs] using h
    have hdir : ‖(PParabolic.FunctionSpaces.Internal.basisVec i,(0 : ℝ))‖ = 1 := by
      simp [Prod.norm_def, hbasis]
    have h := (fderiv ℝ F (chartRep ℓ z,t.val)).le_opNorm
      (PParabolic.FunctionSpaces.Internal.basisVec i,(0 : ℝ))
    rw [Real.norm_eq_abs] at h
    calc
      |fderiv ℝ F (chartRep ℓ z,t.val)
          (PParabolic.FunctionSpaces.Internal.basisVec i,(0 : ℝ))|
          ≤ ‖fderiv ℝ F (chartRep ℓ z,t.val)‖ * 1 := by simpa [hdir] using h
      _ ≤ D * 1 := mul_le_mul_of_nonneg_right
        (hDglobal (chartRep ℓ z) t) (by norm_num)
      _ = D := by ring
  have hgradBound (z : FlatTorus n ℓ) (t : Icc (0 : ℝ) T) :
      ‖periodicGradient ℓ (fun w => Gbase (w,t)) z‖ ≤ K := by
    let c : Space n := fun i => fderiv ℝ F (chartRep ℓ z,t.val)
      (PParabolic.FunctionSpaces.Internal.basisVec i,(0 : ℝ))
    have hc : ‖c‖ ≤ D := by
      apply (pi_norm_le_iff_of_nonneg hDnonneg).2
      intro i
      rw [Real.norm_eq_abs]
      exact hcoord z t i
    have hsliceEq : (fun y : Space n => Gbase (quotient ℓ y,t)) =
        (fun y : Space n => F (y,t.val)) := by
      funext y
      rfl
    have hmap (x : Space n) :
        fderiv ℝ (fun y : Space n => (y,t.val)) x =
          ContinuousLinearMap.inl ℝ (Space n) ℝ := by
      exact (hasFDerivAt_prodMk_left x t.val).fderiv
    have hcomp (x : Space n) :
        fderiv ℝ (fun y : Space n => F (y,t.val)) x =
          (fderiv ℝ F (x,t.val)).comp (ContinuousLinearMap.inl ℝ (Space n) ℝ) := by
      change fderiv ℝ (F ∘ (fun y : Space n => (y,t.val))) x = _
      rw [fderiv_comp]
      · rw [hmap]
      · exact hFderiv (x,t.val)
      · exact (hasFDerivAt_prodMk_left x t.val).differentiableAt
    have hrep : periodicGradient ℓ (fun w => Gbase (w,t)) z =
        PParabolic.HilbertVec.ofVecL n c := by
      change PParabolic.HilbertVec.ofVec
          (fun i => fderiv ℝ (fun y : Space n => Gbase (quotient ℓ y,t))
            (chartRep ℓ z) (PParabolic.FunctionSpaces.Internal.basisVec i)) =
        PParabolic.HilbertVec.ofVec c
      apply congrArg PParabolic.HilbertVec.ofVec
      funext i
      rw [hsliceEq, hcomp]
      rfl
    rw [hrep]
    calc
      ‖PParabolic.HilbertVec.ofVecL n c‖ ≤
          ‖PParabolic.HilbertVec.ofVecL n‖ * ‖c‖ :=
            (PParabolic.HilbertVec.ofVecL n).le_opNorm c
      _ ≤ K := by dsimp [K]; exact mul_le_mul_of_nonneg_left hc (norm_nonneg _)
  have hμ : IsFiniteMeasure (torusVolume n ℓ) := by
    refine ⟨?_⟩
    rw [torusVolume_univ]
    finiteness
  haveI : IsFiniteMeasure (torusVolume n ℓ) := hμ
  let B : ℝ := K ^ p.val * ℓ ^ n
  have hBnonneg : 0 ≤ B := by
    dsimp [B]
    exact mul_nonneg (Real.rpow_nonneg hKnonneg p.val)
      (pow_nonneg (le_of_lt Fact.out) n)
  have hGradEnergy (t : Icc (0 : ℝ) T) :
      (∫ z, ‖periodicGradient ℓ (fun w => Gbase (w,t)) z‖ ^ p.val
        ∂torusVolume n ℓ) ≤ B := by
    let grad : FlatTorus n ℓ → HilbertVec n := periodicGradient ℓ (fun w => Gbase (w,t))
    let f : FlatTorus n ℓ → ℝ := fun z => ‖grad z‖ ^ p.val
    have hgradCont : Continuous grad := by
      dsimp [grad]
      exact continuous_periodicGradient (hsmSlice t)
    have hfmeas : AEStronglyMeasurable f (torusVolume n ℓ) := by
      exact ((Real.continuous_rpow_const (le_of_lt p.pos)).comp hgradCont.norm).aestronglyMeasurable
    have hpow : ∀ z, ‖grad z‖ ^ p.val ≤ K ^ p.val := by
      intro z
      exact Real.rpow_le_rpow (by positivity) (hgradBound z t) p.pos.le
    have hfint : Integrable f (torusVolume n ℓ) :=
      Integrable.of_bound hfmeas (K ^ p.val) (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact hpow z)
    have hcint : Integrable (fun _ : FlatTorus n ℓ => K ^ p.val) (torusVolume n ℓ) :=
      integrable_const _
    have hmono := integral_mono_ae hfint hcint (ae_of_all _ hpow)
    calc
      (∫ z, f z ∂torusVolume n ℓ) ≤ ∫ _z, K ^ p.val ∂torusVolume n ℓ := hmono
      _ = K ^ p.val * ℓ ^ n := by
        rw [integral_const, measureReal_def, torusVolume_univ,
          ENNReal.toReal_ofReal (pow_nonneg (le_of_lt Fact.out) n)]
        simp [ENNReal.ofReal_mul, mul_comm]
  refine ⟨M, D, D, B, hMnonneg, hDnonneg, hDnonneg, hBnonneg, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Gfun, q] using hGcont
  · intro t
    simpa [Gfun, q] using hsmSlice t
  · intro z
    simpa [Gfun, q, F] using hMglobal z
  · intro t z w
    simpa [Gfun, q] using hspatial t z w
  · intro z s t
    simpa [Gfun, q] using htemporal z s t
  · intro t
    exact hGradEnergy t

end PParabolic.Equation.Internal.Resolutivity.Periodic

end
