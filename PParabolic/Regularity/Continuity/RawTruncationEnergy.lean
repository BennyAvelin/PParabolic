/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.RawOpen
public import PParabolic.Equation.Weak.TruncatedEnergySteps
public import PParabolic.Regularity.Continuity.LocalSourceBounds
public import PParabolic.Equation.Weak.WeakMinLimit
public import PParabolic.Regularity.Entropy.Calculus.Holder
public import PParabolic.Regularity.Continuity.NestedLevelSetTelescoping
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Regularity
end Wiener.Resolutivity.Regularity

public section
noncomputable section
open Set MeasureTheory Filter
open Wiener.LocalEnergy.Weak
open scoped ENNReal
namespace Wiener.Resolutivity.Regularity

private theorem integral_prod_slice_mono {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    [SFinite μ] [SFinite ν]
    {f g : α × β → ℝ} (hf : Integrable f (μ.prod ν))
    (hg : Integrable g (μ.prod ν))
    (hle : ∀ᵐ t ∂ν, (∫ x, f (x,t) ∂μ) ≤ ∫ x, g (x,t) ∂μ) :
    (∫ z, f z ∂(μ.prod ν)) ≤ ∫ z, g z ∂(μ.prod ν) := by
  have hfi : Integrable (fun t => ∫ x, f (x,t) ∂μ) ν := hf.integral_prod_right
  have hgi : Integrable (fun t => ∫ x, g (x,t) ∂μ) ν := hg.integral_prod_right
  calc
    (∫ z, f z ∂(μ.prod ν)) = ∫ t, ∫ x, f (x,t) ∂μ ∂ν := integral_prod_symm _ hf
    _ ≤ ∫ t, ∫ x, g (x,t) ∂μ ∂ν := integral_mono_ae hfi hgi hle
    _ = ∫ z, g z ∂(μ.prod ν) := (integral_prod_symm _ hg).symm

private theorem memLp_bound_finite {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] (f : α → ℝ)
    (hf : AEStronglyMeasurable f μ) (C : ℝ)
    (hbound : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) : MemLp f 1 μ :=
  MemLp.of_bound hf C hbound

private theorem compact_exhaustion {n : ℕ}
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) :
    ∃ K : ℕ → Set (PParabolic.Space n × ℝ),
      (∀ m, IsCompact (K m)) ∧ (∀ m, K m ⊆ U) ∧
      (∀ E, IsCompact E → E ⊆ U → ∃ m, E ⊆ K m) := by
  let d : PParabolic.Space n × ℝ → ℝ := fun z => if U = univ then 1 else Metric.infDist z Uᶜ
  let K : ℕ → Set (PParabolic.Space n × ℝ) := fun m =>
    Metric.closedBall 0 ((m:ℝ)+1) ∩ {z | 1/((m:ℝ)+1) ≤ d z}
  have hd : Continuous d := by
    dsimp [d]
    split_ifs with h
    · exact continuous_const
    · exact Metric.continuous_infDist_pt _
  refine ⟨K, ?_, ?_, ?_⟩
  · intro m
    have hc : IsClosed (K m) := by
      dsimp [K]
      exact IsClosed.inter Metric.isClosed_closedBall (isClosed_le continuous_const hd)
    exact (isCompact_closedBall (0 : PParabolic.Space n × ℝ) ((m:ℝ)+1)).of_isClosed_subset
      hc inter_subset_left
  · intro m z hz
    by_cases htop : U = univ
    · simp [htop]
    · by_contra hzU
      have hzC : z ∈ Uᶜ := by simpa only [mem_compl_iff] using hzU
      have hzero : Metric.infDist z Uᶜ = 0 := Metric.infDist_zero_of_mem hzC
      have hpos : 0 < 1/((m:ℝ)+1) := by positivity
      have hzmargin : 1/((m:ℝ)+1) ≤ 0 := by simpa [d, htop, hzero] using hz.2
      exact (not_le_of_gt hpos) hzmargin
  · intro E hE hEU
    obtain ⟨R,hER⟩ := (Metric.isBounded_iff_subset_closedBall (0 : PParabolic.Space n × ℝ)).mp hE.isBounded
    let B := max R 0
    have hmargin : ∃ ρ : ℝ, 0 < ρ ∧ ∀ z ∈ E, ρ ≤ d z := by
      by_cases htop : U = univ
      · refine ⟨1, by norm_num, ?_⟩
        intro z hz
        simp [d, htop]
      · have hcomplement : Uᶜ.Nonempty := by
          by_contra hne
          apply htop
          ext z
          by_cases hz : z ∈ U
          · simp [hz]
          · exact False.elim (hne ⟨z, by simpa only [mem_compl_iff] using hz⟩)
        obtain ⟨ρ,hρ,hbuffer⟩ := hE.exists_cthickening_subset_open hU hEU
        refine ⟨ρ,hρ,?_⟩
        intro z hz
        dsimp [d]
        rw [if_neg htop]
        apply (Metric.le_infDist hcomplement).2
        intro y hy
        by_contra hdist
        have hdist' : dist z y < ρ := lt_of_not_ge hdist
        have hyThick : y ∈ Metric.cthickening ρ E := by
          apply Metric.mem_cthickening_of_dist_le y z ρ E hz
          simpa only [dist_comm] using hdist'.le
        exact hy (hbuffer hyThick)
    obtain ⟨ρ,hρ,hmargin⟩ := hmargin
    obtain ⟨m,hm⟩ := exists_nat_gt (max B (1/ρ))
    have hmB : B < (m:ℝ) := lt_of_le_of_lt (le_max_left _ _) hm
    have hmρ : 1/((m:ℝ)+1) < ρ := by
      apply (div_lt_iff₀ (by positivity : 0 < (m:ℝ)+1)).2
      have hmInv : 1/ρ < (m:ℝ) := lt_of_le_of_lt (le_max_right _ _) hm
      rw [div_lt_iff₀ hρ] at hmInv
      nlinarith
    refine ⟨m, ?_⟩
    intro z hz
    have hzR : dist z 0 ≤ R := Metric.mem_closedBall.mp (hER hz)
    have hRB : R ≤ (m:ℝ)+1 := by
      have hRleB : R ≤ B := le_max_left _ _
      linarith [hmB,hRleB]
    have hzball : z ∈ Metric.closedBall 0 ((m:ℝ)+1) := by
      apply Metric.mem_closedBall.mpr
      exact hzR.trans hRB
    have hzmargin : 1/((m:ℝ)+1) ≤ d z := by
      by_cases htop : U = univ
      · have hmLarge : (1:ℝ) ≤ (m:ℝ)+1 := by
          exact_mod_cast (show (1:ℕ) ≤ m+1 by omega)
        simpa [d, htop] using
          (div_le_one (by positivity : 0 < (m:ℝ)+1)).2 hmLarge
      · have hmρ' : 1/((m:ℝ)+1) ≤ ρ := hmρ.le
        simpa [d, htop] using hmρ'.trans (hmargin z hz)
    exact ⟨hzball,hzmargin⟩

/-- The actual source truncations retain the raw carriers and their literal
strict-sublevel gradients; a compact exhaustion gives level-set locality on
the whole open cylinder. -/
private theorem dr87_raw_truncation_step {n : ℕ} (_hn : 1 ≤ n) (p : PParabolic.Exponent)
    (y : PParabolic.Space n) (R a b k0 : ℝ) (_hR : 0 < R) (_hab : a < b)
    (_hk0 : 0 < k0) (J : ℕ) (_hJ : 0 < J)
    (v : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hraw : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (PParabolic.spaceTimeCylinder (Metric.ball y R) a b) v g) :
    (∀ j ≤ J,
      PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (PParabolic.spaceTimeCylinder (Metric.ball y R) a b)
        (fun z => max (k0 / (2:ℝ)^j - v z) 0)
        (fun z => if v z < k0 / (2:ℝ)^j then -g z else 0)) ∧
    (∀ j ≤ J, ∀ c : ℝ,
      ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder (Metric.ball y R) a b),
        v z = c → g z = 0) := by
  let U := PParabolic.spaceTimeCylinder (Metric.ball y R) a b
  have hU : IsOpen U := by
    dsimp [U,PParabolic.spaceTimeCylinder]
    exact Metric.isOpen_ball.prod isOpen_Ioo
  constructor
  · intro j hj
    exact hraw.lower_positivePart (k0 / (2:ℝ)^j)
  · intro j hj c
    obtain ⟨K,hKcompact,hKU,hKcofinal⟩ := compact_exhaustion U hU
    have hcover : U = ⋃ m : ℕ, K m := by
      ext z
      constructor
      · intro hz
        obtain ⟨m,hm⟩ := hKcofinal {z} isCompact_singleton (by simpa using hz)
        exact mem_iUnion.mpr ⟨m,hm (mem_singleton z)⟩
      · intro hz
        obtain ⟨m,hm⟩ := mem_iUnion.mp hz
        exact hKU m hm
    change ∀ᵐ z ∂volume.restrict U, v z = c → g z = 0
    rw [hcover, ae_restrict_iUnion_iff]
    intro m
    exact hraw.gradient_zero_on_level_compact hU (K m) (hKcompact m) (hKU m) c

/-- Integrate the source slice inequality and apply Hölder on the exact level
strip. The measure is restricted to the source cylinder, so its level sets
are precisely the source sets A_j up to this restriction. -/
private theorem dr87_integrated_strip_step {n : ℕ} (_hn : 1 ≤ n) (p : PParabolic.Exponent)
    (y : PParabolic.Space n) (R a b k0 H G : ℝ) (_hR : 0 < R) (_hab : a < b)
    (hk0 : 0 < k0) (hH : 0 < H) (_hG : 0 < G) (J : ℕ) (_hJ : 0 < J)
    (v : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hraw : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (PParabolic.spaceTimeCylinder (Metric.ball y R) a b) v g)
    (_hvnonneg : ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder (Metric.ball y R) a b), 0 ≤ v z)
    (hSlice : ∀ j < J, ∀ᵐ t ∂volume.restrict (Ioo a b),
      (k0 / (2:ℝ)^j / 2) *
          (PParabolic.FunctionSpaces.spatialMeasure (Metric.ball y R)).real
            {x | v (x,t) < k0 / (2:ℝ)^(j+1)} ≤
        H * ∫ x in {x | k0 / (2:ℝ)^(j+1) ≤ v (x,t) ∧
            v (x,t) < k0 / (2:ℝ)^j}, ‖g (x,t)‖
            ∂PParabolic.FunctionSpaces.spatialMeasure (Metric.ball y R))
    (hEnergy : ∀ j < J,
      Integrable
        (fun z => ‖(if v z < k0 / (2:ℝ)^j then -g z else 0)‖ ^ p.val)
        (volume.restrict (PParabolic.spaceTimeCylinder (Metric.ball y R) a b)) ∧
      (∫ z, ‖(if v z < k0 / (2:ℝ)^j then -g z else 0)‖ ^ p.val
        ∂volume.restrict (PParabolic.spaceTimeCylinder (Metric.ball y R) a b)) ≤
        G * (k0 / (2:ℝ)^j)^p.val *
          (volume.restrict (PParabolic.spaceTimeCylinder (Metric.ball y R) a b)).real univ) :
    ∀ j < J,
      ((k0 / (2:ℝ)^j / 2) *
        (volume.restrict (PParabolic.spaceTimeCylinder (Metric.ball y R) a b)).real
          {z | v z < k0 / (2:ℝ)^(j+1)} ≤
        H * ∫ z in {z | k0 / (2:ℝ)^(j+1) ≤ v z ∧ v z < k0 / (2:ℝ)^j},
          ‖g z‖ ∂volume.restrict (PParabolic.spaceTimeCylinder (Metric.ball y R) a b)) ∧
      H * ∫ z in {z | k0 / (2:ℝ)^(j+1) ≤ v z ∧ v z < k0 / (2:ℝ)^j},
          ‖g z‖ ∂volume.restrict (PParabolic.spaceTimeCylinder (Metric.ball y R) a b) ≤
        H * (G * (k0 / (2:ℝ)^j)^p.val *
          (volume.restrict (PParabolic.spaceTimeCylinder (Metric.ball y R) a b)).real univ)^(1/p.val) *
          ((volume.restrict (PParabolic.spaceTimeCylinder (Metric.ball y R) a b)).real
            {z | k0 / (2:ℝ)^(j+1) ≤ v z ∧ v z < k0 / (2:ℝ)^j})^((p.val-1)/p.val) := by
  classical
  let D := Metric.ball y R
  let U := PParabolic.spaceTimeCylinder D a b
  let μx := PParabolic.FunctionSpaces.spatialMeasure D
  let μt := volume.restrict (Ioo a b)
  let μ := volume.restrict U
  let μprod := μx.prod μt
  have hDbounded : Bornology.IsBounded D := Metric.isBounded_ball
  have hUbounded : Bornology.IsBounded U := hDbounded.prod (Metric.isBounded_Ioo a b)
  have hμfinite : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr hUbounded.measure_lt_top.ne
  have hprod : μprod = μ := by
    dsimp only [μprod, μx, μt, μ, PParabolic.FunctionSpaces.spatialMeasure, U, D]
    rw [PParabolic.spaceTimeCylinder, Measure.prod_restrict, ← Measure.volume_eq_prod]
  let k : ℕ → ℝ := fun j => k0 / (2:ℝ)^j
  let A : ℕ → Set (PParabolic.Space n × ℝ) := fun j => {z | v z < k j}
  let S : ℕ → Set (PParabolic.Space n × ℝ) := fun j =>
    {z | k (j+1) ≤ v z ∧ v z < k j}
  let T : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun j z =>
    if v z < k j then -g z else 0
  have hVprod : AEStronglyMeasurable v μprod := by
    rw [hprod]
    exact hraw.1
  have hV : AEStronglyMeasurable v μ := hraw.1
  have hG : AEStronglyMeasurable g μ := hraw.2.1
  have hA (j : ℕ) : NullMeasurableSet (A j) μ := by
    exact hV.aemeasurable.nullMeasurableSet_preimage measurableSet_Iio
  have hS (j : ℕ) : NullMeasurableSet (S j) μ := by
    exact (hV.aemeasurable.nullMeasurableSet_preimage measurableSet_Ici).inter
      (hV.aemeasurable.nullMeasurableSet_preimage measurableSet_Iio)
  have hAsection (j : ℕ) (t : ℝ)
      (hv : AEStronglyMeasurable (fun x => v (x,t)) μx) :
      NullMeasurableSet {x | v (x,t) < k j} μx :=
    hv.aemeasurable.nullMeasurableSet_preimage measurableSet_Iio
  have hSsection (j : ℕ) (t : ℝ)
      (hv : AEStronglyMeasurable (fun x => v (x,t)) μx) :
      NullMeasurableSet {x | k (j+1) ≤ v (x,t) ∧ v (x,t) < k j} μx :=
    (hv.aemeasurable.nullMeasurableSet_preimage measurableSet_Ici).inter
      (hv.aemeasurable.nullMeasurableSet_preimage measurableSet_Iio)
  have hIndicator (j : ℕ) :
      Integrable ((S j).indicator (fun _ : PParabolic.Space n × ℝ => (1:ℝ))) μ := by
    have hsm : AEStronglyMeasurable ((S j).indicator (fun _ => (1:ℝ))) μ :=
      aestronglyMeasurable_const.indicator₀ (hS j)
    have hmem : MemLp ((S j).indicator (fun _ => (1:ℝ))) 1 μ :=
      @memLp_bound_finite _ _ μ hμfinite
        ((S j).indicator (fun _ => (1:ℝ))) hsm 1 (by
          filter_upwards [] with z
          by_cases hz : z ∈ S j <;> simp [hz])
    exact hmem.integrable (by norm_num)
  have hLevelIntegrable (j : ℕ) (hj : j < J) :
      Integrable (fun z => ‖T j z‖ ^ p.val) μ := by
    simpa only [T, k] using (hEnergy j hj).1
  have hStripIntegrable (j : ℕ) (hj : j < J) :
      Integrable ((S j).indicator (fun z => ‖g z‖)) μ := by
    have hExp : 0 < 1-1/p.val := by
      have hratio : 1/p.val < 1 := (div_lt_one p.pos).2 p.one_lt
      linarith
    have hBasePos : ∀ᵐ z ∂μ, 0 ≤ ‖T j z‖ ^ p.val :=
      Eventually.of_forall fun z => Real.rpow_nonneg (norm_nonneg _) _
    have hIndPos : ∀ᵐ z ∂μ, 0 ≤ (S j).indicator (fun _ : PParabolic.Space n × ℝ => (1:ℝ)) z :=
      Eventually.of_forall fun z => by by_cases hz : z ∈ S j <;> simp [hz]
    have hpow := PParabolic.Regularity.Internal.LocalEnergy.Entropy.integrable_rpow_mul_rpow
      (μ := μ) (f := fun z => ‖T j z‖ ^ p.val)
      (g := (S j).indicator (fun _ : PParabolic.Space n × ℝ => (1:ℝ)))
        (a := 1/p.val) (div_pos one_pos p.pos) (by
        apply (div_lt_one p.pos).2
        exact p.one_lt) hBasePos hIndPos (hLevelIntegrable j hj) (hIndicator j)
    have heq : (fun z => (‖T j z‖ ^ p.val)^(1/p.val) *
          ((S j).indicator (fun _ : PParabolic.Space n × ℝ => (1:ℝ)) z)^(1-1/p.val)) =ᵐ[μ]
        (S j).indicator (fun z => ‖g z‖) := by
      filter_upwards [] with z
      by_cases hz : z ∈ S j
      · have hlt : v z < k j := by
          change k (j+1) ≤ v z ∧ v z < k j at hz
          have hk : k (j+1) = k j / 2 := by
            simp only [k, pow_succ]
            field_simp
          rw [hk] at hz
          exact hz.2
        have hT : T j z = -g z := by simp [T, hlt]
        rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, hT, norm_neg]
        have hexp : p.val * (1/p.val) = 1 := by field_simp [ne_of_gt p.pos]
        rw [← Real.rpow_mul (norm_nonneg (g z)), hexp, Real.rpow_one]
        simp
      · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]
        rw [Real.zero_rpow hExp.ne']
        simp
    exact hpow.congr heq
  intro j hj
  let f : PParabolic.Space n × ℝ → ℝ := fun z =>
    (k j / 2) * (A (j+1)).indicator (fun _ => (1:ℝ)) z
  let q : PParabolic.Space n × ℝ → ℝ := fun z => H * (S j).indicator (fun z => ‖g z‖) z
  have hfmeas : AEStronglyMeasurable f μ := by
    have hInd : AEStronglyMeasurable ((A (j+1)).indicator (fun _ => (1:ℝ))) μ :=
      aestronglyMeasurable_const.indicator₀ (hA (j+1))
    change AEStronglyMeasurable
      (fun z => (k j / 2) * (A (j+1)).indicator (fun _ => (1:ℝ)) z) μ
    exact aestronglyMeasurable_const.mul hInd
  have hfmem : MemLp f 1 μ := by
    have hkhalf : 0 ≤ k j / 2 := by dsimp [k]; positivity
    have hkj : 0 ≤ k j := by dsimp [k]; positivity
    exact @memLp_bound_finite _ _ μ hμfinite f hfmeas (k j / 2) (by
      filter_upwards [] with z
      by_cases hz : z ∈ A (j+1)
      · simp [f, hz, Real.norm_eq_abs, abs_of_nonneg hkj]
      · simp [f, hz, hkhalf])
  have hfμ : Integrable f μ := hfmem.integrable (by norm_num)
  have hqmeas : AEStronglyMeasurable q μ := by
    have hInd : AEStronglyMeasurable ((S j).indicator (fun z => ‖g z‖)) μ :=
      hG.norm.indicator₀ (hS j)
    change AEStronglyMeasurable
      (fun z => H * (S j).indicator (fun z => ‖g z‖) z) μ
    exact aestronglyMeasurable_const.mul hInd
  have hqμ : Integrable q μ := (hStripIntegrable j hj).const_mul H
  have hfprod : Integrable f μprod := by rw [hprod]; exact hfμ
  have hqprod : Integrable q μprod := by rw [hprod]; exact hqμ
  have hVsections := hVprod.prodMk_right
  have hle : ∀ᵐ t ∂μt, (∫ x, f (x,t) ∂μx) ≤ ∫ x, q (x,t) ∂μx := by
    filter_upwards [hSlice j hj, hVsections] with t hs hv
    have hLow := hAsection (j+1) t hv
    have hBand := hSsection j t hv
    have hleft : (∫ x, f (x,t) ∂μx) =
        (k j / 2) * μx.real {x | v (x,t) < k (j+1)} := by
      change (∫ x, (k j / 2) * (A (j+1)).indicator (fun _ => (1:ℝ)) (x,t) ∂μx) = _
      rw [integral_const_mul]
      congr 1
      calc
        (∫ x, (A (j+1)).indicator (fun _ => (1:ℝ)) (x,t) ∂μx) =
            ∫ x in {x | v (x,t) < k (j+1)}, (1:ℝ) ∂μx := by
          have hsection :
              (fun x => (A (j+1)).indicator (fun _ => (1:ℝ)) (x,t)) =ᵐ[μx]
                ({x | v (x,t) < k (j+1)}.indicator (fun _ => (1:ℝ))) := by
            filter_upwards [] with x
            change (if v (x,t) < k (j+1) then (1:ℝ) else 0) =
              (if v (x,t) < k (j+1) then (1:ℝ) else 0)
            rfl
          rw [integral_congr_ae hsection, integral_indicator₀ hLow]
        _ = μx.real {x | v (x,t) < k (j+1)} := by
          simp [Measure.real, smul_eq_mul]
    have hright : (∫ x, q (x,t) ∂μx) =
        H * ∫ x in {x | k (j+1) ≤ v (x,t) ∧ v (x,t) < k j},
          ‖g (x,t)‖ ∂μx := by
      change (∫ x, H * (S j).indicator (fun z => ‖g z‖) (x,t) ∂μx) = _
      rw [integral_const_mul]
      congr 1
      calc
        (∫ x, (S j).indicator (fun z => ‖g z‖) (x,t) ∂μx) =
            ∫ x in {x | k (j+1) ≤ v (x,t) ∧ v (x,t) < k j},
              ‖g (x,t)‖ ∂μx := by
          calc
            _ = ∫ x, {x | k (j+1) ≤ v (x,t) ∧ v (x,t) < k j}.indicator
                (fun x => ‖g (x,t)‖) x ∂μx := by
              apply integral_congr_ae
              filter_upwards [] with x
              rfl
            _ = _ := integral_indicator₀ hBand
        _ = _ := rfl
    rw [hleft, hright]
    simpa [k] using hs
  have hprodle := integral_prod_slice_mono hfprod hqprod hle
  have hleftGlobal : (∫ z, f z ∂μ) =
      (k j / 2) * μ.real (A (j+1)) := by
    change (∫ z, (k j / 2) * (A (j+1)).indicator (fun _ => (1:ℝ)) z ∂μ) = _
    rw [integral_const_mul, integral_indicator₀ (hA (j+1))]
    simp [Measure.real, smul_eq_mul]
  have hrightGlobal : (∫ z, q z ∂μ) =
      H * ∫ z in S j, ‖g z‖ ∂μ := by
    change (∫ z, H * (S j).indicator (fun z => ‖g z‖) z ∂μ) = _
    rw [integral_const_mul, integral_indicator₀ (hS j)]
  have hprod' : μx.prod μt = μ := by simpa [μprod] using hprod
  rw [hprod'] at hprodle
  rw [hleftGlobal, hrightGlobal] at hprodle
  have hholder := PParabolic.Regularity.Internal.LocalEnergy.Entropy.integral_rpow_mul_rpow_le
    (μ := μ) (f := fun z => ‖T j z‖ ^ p.val)
    (g := (S j).indicator (fun _ : PParabolic.Space n × ℝ => (1:ℝ)))
    (a := 1/p.val) (div_pos one_pos p.pos) (by
      apply (div_lt_one p.pos).2
      exact p.one_lt)
    (Eventually.of_forall fun z => Real.rpow_nonneg (norm_nonneg _) _)
    (Eventually.of_forall fun z => by by_cases hz : z ∈ S j <;> simp [hz])
    (hLevelIntegrable j hj) (hIndicator j)
  have hHolderEq : (∫ z, (‖T j z‖ ^ p.val)^(1/p.val) *
        ((S j).indicator (fun _ : PParabolic.Space n × ℝ => (1:ℝ)) z)^(1-1/p.val) ∂μ) =
      ∫ z in S j, ‖g z‖ ∂μ := by
    have hExp : 0 < 1-1/p.val := by
      have hratio : 1/p.val < 1 := (div_lt_one p.pos).2 p.one_lt
      linarith
    have heq : (fun z => (‖T j z‖ ^ p.val)^(1/p.val) *
          ((S j).indicator (fun _ : PParabolic.Space n × ℝ => (1:ℝ)) z)^(1-1/p.val)) =ᵐ[μ]
        (S j).indicator (fun z => ‖g z‖) := by
      filter_upwards [] with z
      by_cases hz : z ∈ S j
      · have hlt : v z < k j := by
          change k (j+1) ≤ v z ∧ v z < k j at hz
          have hk : k (j+1) = k j / 2 := by
            simp only [k, pow_succ]
            field_simp
          rw [hk] at hz
          exact hz.2
        have hT : T j z = -g z := by simp [T, hlt]
        rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, hT, norm_neg]
        have hexp : p.val * (1/p.val) = 1 := by field_simp [ne_of_gt p.pos]
        rw [← Real.rpow_mul (norm_nonneg (g z)), hexp, Real.rpow_one]
        simp
      · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]
        rw [Real.zero_rpow hExp.ne']
        simp
    calc
      _ = ∫ z, (S j).indicator (fun z => ‖g z‖) z ∂μ := integral_congr_ae heq
      _ = _ := integral_indicator₀ (hS j)
  have hMeasureEq : (∫ z, (S j).indicator (fun _ : PParabolic.Space n × ℝ => (1:ℝ)) z ∂μ) =
      μ.real (S j) := by
    rw [integral_indicator₀ (hS j)]
    simp [Measure.real, smul_eq_mul]
  have hEnergyBound := (hEnergy j hj).2
  have hStripBound :
      (∫ z in S j, ‖g z‖ ∂μ) ≤
        (G * (k j)^p.val * μ.real univ)^(1/p.val) *
          (μ.real (S j))^((p.val-1)/p.val) := by
    have hexp : 1-1/p.val = (p.val-1)/p.val := by
      field_simp [ne_of_gt p.pos]
    have hholder' :
        (∫ z in S j, ‖g z‖ ∂μ) ≤
          (∫ z, ‖T j z‖ ^ p.val ∂μ)^(1/p.val) *
            (μ.real (S j))^((p.val-1)/p.val) := by
      calc
        _ = ∫ z, (‖T j z‖ ^ p.val)^(1/p.val) *
              ((S j).indicator (fun _ : PParabolic.Space n × ℝ => (1:ℝ)) z)^(1-1/p.val) ∂μ := hHolderEq.symm
        _ ≤ _ := hholder
        _ = _ := by rw [hMeasureEq, hexp]
    exact hholder'.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (integral_nonneg fun z =>
        Real.rpow_nonneg (norm_nonneg _) _) hEnergyBound
        (div_nonneg zero_le_one p.pos.le))
      (Real.rpow_nonneg (measureReal_nonneg) _))
  refine ⟨?_, ?_⟩
  · simpa [A, k] using hprodle
  · calc
      H * (∫ z in S j, ‖g z‖ ∂μ) ≤
          H * ((G * (k j)^p.val * μ.real univ)^(1/p.val) *
            (μ.real (S j))^((p.val-1)/p.val)) :=
        mul_le_mul_of_nonneg_left hStripBound hH.le
      _ = H * (G * (k j)^p.val * μ.real univ)^(1/p.val) *
          (μ.real (S j))^((p.val-1)/p.val) := by ring

private theorem dr87_common_time_slices {n : ℕ} (p : PParabolic.Exponent)
    (y : PParabolic.Space n) (R a b : ℝ) (hR : 0 < R) (hab : a < b)
    (v : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hraw : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (PParabolic.spaceTimeCylinder (Metric.ball y R) a b) v g) :
    (let r : ℕ → ℝ := fun m => R - min (R/4) (1/((m:ℝ)+1));
    (∀ m, 0 < r m ∧ r m < R) ∧
      (⋃ m, Metric.ball y (r m)) = Metric.ball y R ∧
      ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ m,
        MemLp (fun x => v (x,t)) p.q (PParabolic.FunctionSpaces.spatialMeasure (Metric.ball y (r m))) ∧
        MemLp (fun x => g (x,t)) p.q (PParabolic.FunctionSpaces.spatialMeasure (Metric.ball y (r m))) ∧
        PParabolic.FunctionSpaces.HasWeakGradientOn (Metric.ball y (r m)) (fun x => v (x,t))
          (fun x i => g (x,t) i)) := by
  classical
  let r : ℕ → ℝ := fun m => R - min (R/4) (1/((m:ℝ)+1))
  let δ : ℕ → ℝ := fun m => min ((b-a)/4) (1/((m:ℝ)+1))
  let s : ℕ → ℝ := fun m => a + δ m
  let T : ℕ → ℝ := fun m => b - δ m
  have hrpos (m : ℕ) : 0 < r m := by
    dsimp [r]
    have hmin : min (R/4) (1/((m:ℝ)+1)) ≤ R/4 := min_le_left _ _
    nlinarith
  have hrlt (m : ℕ) : r m < R := by
    dsimp [r]
    have hmin : 0 < min (R/4) (1/((m:ℝ)+1)) :=
      (lt_min_iff).2 ⟨by positivity, by positivity⟩
    linarith
  have hδpos (m : ℕ) : 0 < δ m := by
    dsimp [δ]
    exact (lt_min_iff).2 ⟨by linarith [hab], by positivity⟩
  have hδle (m : ℕ) : δ m ≤ (b-a)/4 := by
    dsimp [δ]
    exact min_le_left _ _
  have htimebounds (m : ℕ) : a < s m ∧ s m < T m ∧ T m < b := by
    dsimp [s,T]
    constructor
    · dsimp [δ]
      linarith [hδpos m]
    constructor
    · have hδ := hδle m
      linarith
    · dsimp [δ]
      linarith [hδpos m]
  have hspatialUnion : (⋃ m, Metric.ball y (r m)) = Metric.ball y R := by
    ext x
    constructor
    · intro hx
      obtain ⟨m,hm⟩ := mem_iUnion.mp hx
      exact Metric.mem_ball.mpr ((Metric.mem_ball.mp hm).trans (hrlt m))
    · intro hx
      have hgap : 0 < R - dist x y := sub_pos.mpr (Metric.mem_ball.mp hx)
      obtain ⟨m,hm⟩ := exists_nat_gt (1/(R-dist x y))
      have hprod : 1 < (R-dist x y)*((m:ℝ)+1) := by
        have hprod' : 1 < (m:ℝ)*(R-dist x y) := by
          rw [div_lt_iff₀ hgap] at hm
          nlinarith
        nlinarith [hgap]
      have hsmall : 1/((m:ℝ)+1) < R-dist x y :=
        (div_lt_iff₀ (by positivity : 0 < (m:ℝ)+1)).2 hprod
      have hmin : min (R/4) (1/((m:ℝ)+1)) < R-dist x y :=
        (min_le_right _ _).trans_lt hsmall
      apply mem_iUnion.mpr
      refine ⟨m, Metric.mem_ball.mpr ?_⟩
      dsimp [r]
      linarith
  have htimeUnion : (⋃ m, Ioo (s m) (T m)) = Ioo a b := by
    ext t
    constructor
    · intro ht
      obtain ⟨m,hm⟩ := mem_iUnion.mp ht
      have htb := (htimebounds m).2.2
      exact ⟨(htimebounds m).1.trans hm.1, hm.2.trans htb⟩
    · intro ht
      have hta : 0 < t-a := sub_pos.mpr ht.1
      have hbt : 0 < b-t := sub_pos.mpr ht.2
      let d := min (t-a) (b-t)
      have hd : 0 < d := (lt_min_iff).2 ⟨hta,hbt⟩
      obtain ⟨m,hm⟩ := exists_nat_gt (1/d)
      have hprod : 1 < d*((m:ℝ)+1) := by
        have hprod' : 1 < (m:ℝ)*d := by
          rw [div_lt_iff₀ hd] at hm
          nlinarith
        nlinarith [hd]
      have hsmall : 1/((m:ℝ)+1) < d :=
        (div_lt_iff₀ (by positivity : 0 < (m:ℝ)+1)).2 hprod
      have hδsmall : δ m < d := by
        dsimp [δ]
        exact (min_le_right _ _).trans_lt hsmall
      apply mem_iUnion.mpr
      refine ⟨m, ?_⟩
      rw [mem_Ioo]
      have hda : d ≤ t-a := min_le_left _ _
      have hdb : d ≤ b-t := min_le_right _ _
      constructor <;> dsimp [s,T] <;> linarith [hδsmall,hda,hdb]
  have hP (m l : ℕ) :
      ∀ᵐ t ∂volume.restrict (Ioo (s l) (T l)),
        MemLp (fun x => v (x,t)) p.q (PParabolic.FunctionSpaces.spatialMeasure (Metric.ball y (r m))) ∧
        MemLp (fun x => g (x,t)) p.q (PParabolic.FunctionSpaces.spatialMeasure (Metric.ball y (r m))) ∧
        PParabolic.FunctionSpaces.HasWeakGradientOn (Metric.ball y (r m)) (fun x => v (x,t))
          (fun x i => g (x,t) i) := by
    let D := Metric.ball y (r m)
    let μ := volume.restrict D
    let ν := volume.restrict (Ioo (s l) (T l))
    have hDopen : IsOpen D := Metric.isOpen_ball
    have hDclosure : IsCompact (closure D) := by
      have hc : IsCompact (Metric.closedBall y (r m)) := isCompact_closedBall y (r m)
      exact hc.of_isClosed_subset isClosed_closure Metric.closure_ball_subset_closedBall
    have hDsub : closure D ⊆ Metric.ball y R := by
      intro x hx
      have hx' := Metric.mem_closedBall.mp (Metric.closure_ball_subset_closedBall hx)
      exact Metric.mem_ball.mpr (hx'.trans_lt (hrlt m))
    have hsubset : closure D ×ˢ Icc (s l) (T l) ⊆ PParabolic.spaceTimeCylinder (Metric.ball y R) a b := by
      rintro ⟨x,t⟩ ⟨hx,ht⟩
      exact ⟨hDsub hx, ⟨lt_of_lt_of_le (htimebounds l).1 ht.1,
        lt_of_le_of_lt ht.2 (htimebounds l).2.2⟩⟩
    have hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D (s l) (T l) v g :=
      hraw.2.2 D hDopen hDclosure (s l) (T l) (htimebounds l).2.1 hsubset
    have hbD : Bornology.IsBounded D := Metric.isBounded_ball
    let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hbD.measure_lt_top.ne
    let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
    have hvm : ∀ᵐ t ∂ν, MemLp (fun x => v (x,t)) p.q μ := by
      have hh : MemLp v p.q (μ.prod ν) := by
        simpa [μ,ν,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure] using hE.value_memLp
      simpa [μ] using (PParabolic.Analysis.Internal.ae_memLp_sections p hh)
    have hgm : ∀ᵐ t ∂ν, MemLp (fun x => g (x,t)) p.q μ := by
      have hh : MemLp g p.q (μ.prod ν) := by
        simpa [μ,ν,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure] using hE.gradient_memLp
      simpa [μ] using (PParabolic.Analysis.Internal.ae_memLp_sections p hh)
    have hw : ∀ᵐ t ∂ν, PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => v (x,t))
        (fun x i => g (x,t) i) := by
      simpa [ν] using hE.weakGradient
    filter_upwards [hvm,hgm,hw] with t hv hg hw
    exact ⟨hv,hg,hw⟩
  have hPfull (m : ℕ) :
      ∀ᵐ t ∂volume.restrict (Ioo a b),
        MemLp (fun x => v (x,t)) p.q (PParabolic.FunctionSpaces.spatialMeasure (Metric.ball y (r m))) ∧
        MemLp (fun x => g (x,t)) p.q (PParabolic.FunctionSpaces.spatialMeasure (Metric.ball y (r m))) ∧
        PParabolic.FunctionSpaces.HasWeakGradientOn (Metric.ball y (r m)) (fun x => v (x,t))
          (fun x i => g (x,t) i) := by
    rw [← htimeUnion, ae_restrict_iUnion_iff]
    intro l
    exact hP m l
  have hcommon : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ m,
      MemLp (fun x => v (x,t)) p.q (PParabolic.FunctionSpaces.spatialMeasure (Metric.ball y (r m))) ∧
      MemLp (fun x => g (x,t)) p.q (PParabolic.FunctionSpaces.spatialMeasure (Metric.ball y (r m))) ∧
      PParabolic.FunctionSpaces.HasWeakGradientOn (Metric.ball y (r m)) (fun x => v (x,t))
        (fun x i => g (x,t) i) :=
    ae_all_iff.mpr hPfull
  exact ⟨(fun m => ⟨hrpos m,hrlt m⟩),hspatialUnion,hcommon⟩

/-- Assuming the slice strip bound (`hSlice`) and truncated-gradient energy
bounds (`hEnergy`), the truncations have the stated energy, level-set locality,
strip decomposition, and integrated estimates. -/
private theorem dr87_step1_claim1 {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (y : PParabolic.Space n) (R a b k0 H G : ℝ) (hR : 0 < R) (hab : a < b)
    (hk0 : 0 < k0) (hH : 0 < H) (hGpos : 0 < G) (J : ℕ) (hJ : 0 < J)
    (v : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hraw : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (PParabolic.spaceTimeCylinder (Metric.ball y R) a b) v g)
    (hvnonneg : ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder (Metric.ball y R) a b), 0 ≤ v z)
    (hSlice : ∀ j < J, ∀ᵐ t ∂volume.restrict (Ioo a b),
      (k0 / (2:ℝ)^j / 2) * (PParabolic.FunctionSpaces.spatialMeasure (Metric.ball y R)).real
          {x | v (x,t) < k0 / (2:ℝ)^(j+1)} ≤
        H * ∫ x in {x | k0 / (2:ℝ)^(j+1) ≤ v (x,t) ∧
            v (x,t) < k0 / (2:ℝ)^j}, ‖g (x,t)‖ ∂PParabolic.FunctionSpaces.spatialMeasure (Metric.ball y R))
    (hEnergy : ∀ j < J,
      Integrable (fun z => ‖(if v z < k0 / (2:ℝ)^j then -g z else 0)‖ ^ p.val)
        (volume.restrict (PParabolic.spaceTimeCylinder (Metric.ball y R) a b)) ∧
      (∫ z, ‖(if v z < k0 / (2:ℝ)^j then -g z else 0)‖ ^ p.val
        ∂volume.restrict (PParabolic.spaceTimeCylinder (Metric.ball y R) a b)) ≤
        G * (k0 / (2:ℝ)^j)^p.val *
          (volume.restrict (PParabolic.spaceTimeCylinder (Metric.ball y R) a b)).real univ) :
    (let r : ℕ → ℝ := fun m => R - min (R/4) (1/((m:ℝ)+1));
      (∀ m, 0 < r m ∧ r m < R) ∧
        (⋃ m, Metric.ball y (r m)) = Metric.ball y R ∧
        ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ m,
          MemLp (fun x => v (x,t)) p.q (PParabolic.FunctionSpaces.spatialMeasure (Metric.ball y (r m))) ∧
          MemLp (fun x => g (x,t)) p.q (PParabolic.FunctionSpaces.spatialMeasure (Metric.ball y (r m))) ∧
          PParabolic.FunctionSpaces.HasWeakGradientOn (Metric.ball y (r m)) (fun x => v (x,t))
            (fun x i => g (x,t) i)) ∧
    PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p
      (PParabolic.spaceTimeCylinder (Metric.ball y R) a b) v ∧
    PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
      (PParabolic.spaceTimeCylinder (Metric.ball y R) a b) v g ∧
    (∀ j ≤ J,
      PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (PParabolic.spaceTimeCylinder (Metric.ball y R) a b)
        (fun z => max (k0 / (2:ℝ)^j - v z) 0)
        (fun z => if v z < k0 / (2:ℝ)^j then -g z else 0)) ∧
    (∀ j ≤ J, ∀ c : ℝ,
      ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder (Metric.ball y R) a b),
        v z = c → g z = 0) ∧
    (∀ j < J,
      {z | k0 / (2:ℝ)^(j+1) ≤ v z ∧ v z < k0 / (2:ℝ)^j} =
        {z | v z < k0 / (2:ℝ)^j} \ {z | v z < k0 / (2:ℝ)^(j+1)}) ∧
    (∀ j < J,
      PParabolic.spaceTimeCylinder (Metric.ball y R) a b ∩
        {z | k0 / (2:ℝ)^(j+1) ≤ v z ∧ v z < k0 / (2:ℝ)^j} =
      (PParabolic.spaceTimeCylinder (Metric.ball y R) a b ∩ {z | v z < k0 / (2:ℝ)^j}) \
        (PParabolic.spaceTimeCylinder (Metric.ball y R) a b ∩ {z | v z < k0 / (2:ℝ)^(j+1)})) ∧
    (∀ j < J, ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder (Metric.ball y R) a b),
      k0 / (2:ℝ)^(j+1) ≤ v z ∧ v z < k0 / (2:ℝ)^j →
        ‖g z‖ = ‖if v z < k0 / (2:ℝ)^j then -g z else 0‖) ∧
    (∀ j < J,
      (k0 / (2:ℝ)^j / 2) *
        (volume.restrict (PParabolic.spaceTimeCylinder (Metric.ball y R) a b)).real
          {z | v z < k0 / (2:ℝ)^(j+1)} ≤
        H * ∫ z in {z | k0 / (2:ℝ)^(j+1) ≤ v z ∧ v z < k0 / (2:ℝ)^j},
          ‖g z‖ ∂volume.restrict (PParabolic.spaceTimeCylinder (Metric.ball y R) a b) ∧
      H * ∫ z in {z | k0 / (2:ℝ)^(j+1) ≤ v z ∧ v z < k0 / (2:ℝ)^j},
          ‖g z‖ ∂volume.restrict (PParabolic.spaceTimeCylinder (Metric.ball y R) a b) ≤
        H * (G * (k0 / (2:ℝ)^j)^p.val *
          (volume.restrict (PParabolic.spaceTimeCylinder (Metric.ball y R) a b)).real univ)^(1/p.val) *
          ((volume.restrict (PParabolic.spaceTimeCylinder (Metric.ball y R) a b)).real
            {z | k0 / (2:ℝ)^(j+1) ≤ v z ∧ v z < k0 / (2:ℝ)^j})^((p.val-1)/p.val)) ∧
    ∀ j < J,
      (k0 / (2:ℝ)^j / 2) *
        (volume.restrict (PParabolic.spaceTimeCylinder (Metric.ball y R) a b)).real
          {z | v z < k0 / (2:ℝ)^(j+1)} ≤
        H * (G * (k0 / (2:ℝ)^j)^p.val *
          (volume.restrict (PParabolic.spaceTimeCylinder (Metric.ball y R) a b)).real univ)^(1/p.val) *
          ((volume.restrict (PParabolic.spaceTimeCylinder (Metric.ball y R) a b)).real
            ({z | v z < k0 / (2:ℝ)^j} \ {z | v z < k0 / (2:ℝ)^(j+1)}))^((p.val-1)/p.val) := by
  classical
  have hrawstep := dr87_raw_truncation_step hn p y R a b k0 hR hab hk0 J hJ v g hraw
  have hintegrated := dr87_integrated_strip_step hn p y R a b k0 H G hR hab hk0
    hH hGpos J hJ v g hraw hvnonneg hSlice hEnergy
  refine ⟨dr87_common_time_slices p y R a b hR hab v g hraw,
    hraw.hasLocalBochnerSobolev, hraw.hasCoherentSpatialGradient,
    hrawstep.1, hrawstep.2, ?_, ?_, ?_, ⟨hintegrated, ?_⟩⟩
  · intro j hj
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff]
    constructor
    · rintro ⟨hlow, hhigh⟩
      exact ⟨hhigh, not_lt.mpr hlow⟩
    · rintro ⟨hhigh, hnotlow⟩
      exact ⟨le_of_not_gt hnotlow, hhigh⟩
  · intro j _
    ext z
    simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hQ, hlow, hhigh⟩
      refine ⟨⟨hQ, hhigh⟩, ?_⟩
      intro hnext
      exact (not_lt_of_ge hlow) hnext.2
    · rintro ⟨⟨hQ, hhigh⟩, hnot⟩
      have hnotlow : ¬ v z < k0 / (2:ℝ)^(j+1) := by
        intro hlt
        exact hnot ⟨hQ, hlt⟩
      exact ⟨hQ, le_of_not_gt hnotlow, hhigh⟩
  · intro j hj
    filter_upwards [] with z hz
    have hz' : v z < k0 / (2:ℝ)^j := hz.2
    simp [hz']
  · intro j hj
    have hband :
        {z | k0 / (2:ℝ)^(j+1) ≤ v z ∧ v z < k0 / (2:ℝ)^j} =
          {z | v z < k0 / (2:ℝ)^j} \ {z | v z < k0 / (2:ℝ)^(j+1)} := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff]
      constructor
      · rintro ⟨hlow, hhigh⟩
        exact ⟨hhigh, not_lt.mpr hlow⟩
      · rintro ⟨hhigh, hnotlow⟩
        exact ⟨le_of_not_gt hnotlow, hhigh⟩
    have hInt := hintegrated j hj
    rw [hband] at hInt
    exact hInt.1.trans hInt.2

private theorem dr87_source_cylinder_measure_pos {n : ℕ} (y : PParabolic.Space n) {R a b : ℝ}
    (hR : 0 < R) (hab : a < b) :
    0 < (volume.restrict (PParabolic.spaceTimeCylinder (Metric.ball y R) a b)).real univ := by
  let U := PParabolic.spaceTimeCylinder (Metric.ball y R) a b
  have hUopen : IsOpen U := by
    dsimp [U, PParabolic.spaceTimeCylinder]
    exact Metric.isOpen_ball.prod isOpen_Ioo
  have hpoint : (y, (a+b)/2) ∈ U := by
    change (y, (a+b)/2) ∈ Metric.ball y R ×ˢ Ioo a b
    exact ⟨Metric.mem_ball_self hR, ⟨by linarith, by linarith⟩⟩
  have hpos : 0 < volume U := hUopen.measure_pos volume ⟨(y, (a+b)/2), hpoint⟩
  have hbounded : Bornology.IsBounded U :=
    (Metric.isBounded_ball : Bornology.IsBounded (Metric.ball y R)).prod
      (Metric.isBounded_Ioo a b)
  simp only [Measure.real, Measure.restrict_apply_univ]
  exact ENNReal.toReal_pos (ne_of_gt hpos) (ne_of_lt hbounded.measure_lt_top)

private theorem dr87_restricted_measure_inter {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (U B : Set α) (hU : MeasurableSet U) :
    (μ.restrict U).real (Set.inter U B) = (μ.restrict U).real B := by
  have hAE : Set.inter U B =ᵐ[μ.restrict U] B := by
    filter_upwards [ae_restrict_mem hU] with x hx
    apply propext
    change (x ∈ U ∧ x ∈ B) ↔ x ∈ B
    exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
  unfold Measure.real
  congr 1
  exact measure_congr hAE

private theorem dr87_level_step_algebra {p H G k Q S x : ℝ}
    (hp : 1 < p) (hH : 0 < H) (hG : 0 < G) (hk : 0 < k)
    (hQ : 0 ≤ Q) (hS : 0 ≤ S) (hx : 0 ≤ x)
    (hineq : (k / 2) * x ≤ H * (G * k^p * Q)^(1/p) * S^((p-1)/p)) :
    x^(p/(p-1)) ≤ (2*H)^(p/(p-1)) * G^(1/(p-1)) *
      Q^(1/(p-1)) * S := by
  let α : ℝ := p/(p-1)
  let β : ℝ := (p-1)/p
  let γ : ℝ := 1/(p-1)
  have hα : 0 < α := by dsimp [α]; positivity
  have hβ : 0 < β := by dsimp [β]; positivity
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hRatio : x ≤ (H * (G * k^p * Q)^(1/p) * S^β) / (k/2) := by
    apply (le_div_iff₀ (by positivity : 0 < k/2)).2
    nlinarith [hineq]
  have hCalc :
      ((H * (G * k^p * Q)^(1/p) * S^β) / (k/2))^α =
        (2*H)^α * G^γ * Q^γ * S := by
    have hQk : 0 ≤ G * k^p * Q :=
      mul_nonneg (mul_nonneg hG.le (Real.rpow_nonneg hk.le _)) hQ
    have hnum : 0 ≤ H * (G * k^p * Q)^(1/p) * S^β :=
      mul_nonneg (mul_nonneg hH.le (Real.rpow_nonneg hQk _)) (Real.rpow_nonneg hS _)
    have hpowK : 0 < k^α := Real.rpow_pos_of_pos hk α
    have hqdiv : (1/p)*α = γ := by
      dsimp [α, γ]
      field_simp [ne_of_gt (show 0 < p by linarith [hp])]
    have hqbeta : β*α = 1 := by
      dsimp [α, β]
      field_simp [ne_of_gt (show 0 < p by linarith [hp]),
        ne_of_gt (show 0 < p-1 by linarith [hp])]
    have hpgamma : p*γ = α := by
      dsimp [α, γ]
      field_simp [ne_of_gt (show 0 < p by linarith [hp]),
        ne_of_gt (show 0 < p-1 by linarith [hp])]
    rw [Real.div_rpow hnum (by positivity)]
    rw [Real.mul_rpow (mul_nonneg hH.le (Real.rpow_nonneg hQk _))
      (Real.rpow_nonneg hS _)]
    rw [Real.mul_rpow hH.le (Real.rpow_nonneg hQk _)]
    rw [← Real.rpow_mul hQk, hqdiv, ← Real.rpow_mul hS, hqbeta, Real.rpow_one]
    rw [Real.mul_rpow (mul_nonneg hG.le (Real.rpow_nonneg hk.le _)) hQ]
    rw [Real.mul_rpow hG.le (Real.rpow_nonneg hk.le _)]
    rw [← Real.rpow_mul hk.le, hpgamma]
    rw [Real.div_rpow hk.le (by norm_num : (0:ℝ) ≤ 2)]
    field_simp [ne_of_gt hpowK]
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hH.le]
    ring
  exact (Real.rpow_le_rpow hx hRatio hα.le).trans_eq hCalc

/-- Assuming the slice strip bound (`hSlice`) and truncated-gradient energy
bounds (`hEnergy`), the powered recurrence and telescoping estimate hold for
the `A_j` measures under the restricted measure on `Q`. -/
theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr87_step1_claim2 {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (y : PParabolic.Space n) (R a b k0 H G : ℝ) (hR : 0 < R) (hab : a < b)
    (hk0 : 0 < k0) (hH : 0 < H) (hGpos : 0 < G) (J : ℕ) (hJ : 0 < J)
    (v : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hraw : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (PParabolic.spaceTimeCylinder (Metric.ball y R) a b) v g)
    (_hvnonneg : ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder (Metric.ball y R) a b), 0 ≤ v z)
    (hSlice : ∀ j < J, ∀ᵐ t ∂volume.restrict (Ioo a b),
      (k0 / (2:ℝ)^j / 2) * (PParabolic.FunctionSpaces.spatialMeasure (Metric.ball y R)).real
          {x | v (x,t) < k0 / (2:ℝ)^(j+1)} ≤
        H * ∫ x in {x | k0 / (2:ℝ)^(j+1) ≤ v (x,t) ∧
            v (x,t) < k0 / (2:ℝ)^j}, ‖g (x,t)‖ ∂PParabolic.FunctionSpaces.spatialMeasure (Metric.ball y R))
    (hEnergy : ∀ j < J,
      Integrable (fun z => ‖(if v z < k0 / (2:ℝ)^j then -g z else 0)‖ ^ p.val)
        (volume.restrict (PParabolic.spaceTimeCylinder (Metric.ball y R) a b)) ∧
      (∫ z, ‖(if v z < k0 / (2:ℝ)^j then -g z else 0)‖ ^ p.val
        ∂volume.restrict (PParabolic.spaceTimeCylinder (Metric.ball y R) a b)) ≤
        G * (k0 / (2:ℝ)^j)^p.val *
          (volume.restrict (PParabolic.spaceTimeCylinder (Metric.ball y R) a b)).real univ) :
    let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (Metric.ball y R) a b
    let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict Q
    let k : ℕ → ℝ := fun j => k0 / (2:ℝ)^j
    let A : ℕ → Set (PParabolic.Space n × ℝ) := fun j => {z | v z < k j}
    let C : ℝ := (2*H)^(p.val/(p.val-1)) * G^(1/(p.val-1))
    (∀ j < J, (μ.real (A (j+1)))^(p.val/(p.val-1)) ≤
      C * (μ.real univ)^(1/(p.val-1)) * μ.real (A j \ A (j+1))) ∧
    ((J:ℝ) * (μ.real (A J))^(p.val/(p.val-1)) ≤
      C * (μ.real univ)^(p.val/(p.val-1))) ∧
    μ.real (A J) ≤ (C/(J:ℝ))^((p.val-1)/p.val) * μ.real univ := by
  classical
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (Metric.ball y R) a b
  let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict Q
  let k : ℕ → ℝ := fun j => k0 / (2:ℝ)^j
  let A : ℕ → Set (PParabolic.Space n × ℝ) := fun j => {z | v z < k j}
  let S : ℕ → Set (PParabolic.Space n × ℝ) := fun j =>
    {z | k (j+1) ≤ v z ∧ v z < k j}
  let C : ℝ := (2*H)^(p.val/(p.val-1)) * G^(1/(p.val-1))
  have hQbounded : Bornology.IsBounded Q :=
    (Metric.isBounded_ball : Bornology.IsBounded (Metric.ball y R)).prod
      (Metric.isBounded_Ioo a b)
  have hμfinite : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr hQbounded.measure_lt_top.ne
  have hQpos : 0 < μ.real univ := by
    dsimp [μ, Q]
    exact Wiener.Resolutivity.Regularity.dr87_source_cylinder_measure_pos y hR hab
  let vM : PParabolic.Space n × ℝ → ℝ := hraw.1.mk v
  have hvM_meas : Measurable vM := hraw.1.measurable_mk
  have hvAE : v =ᵐ[μ] vM := hraw.1.ae_eq_mk
  let Abar : ℕ → Set (PParabolic.Space n × ℝ) := fun j => {z | vM z < k j}
  have hAmeas : ∀ j ≤ J, MeasurableSet (Abar j) := by
    intro j _
    exact measurableSet_Iio.preimage hvM_meas
  have hAbarAE : ∀ j ≤ J, Abar j =ᵐ[μ] A j := by
    intro j _
    filter_upwards [hvAE] with z hz
    apply propext
    change (vM z < k j) ↔ (v z < k j)
    rw [← hz]
  have hAmeasure : ∀ j ≤ J, μ.real (Abar j) = μ.real (A j) := by
    intro j hj
    unfold Measure.real
    congr 1
    exact measure_congr (hAbarAE j hj)
  have hAbarMono : ∀ j < J, Abar (j+1) ⊆ Abar j := by
    intro j _ z hz
    change vM z < k (j+1) at hz
    have hknext : k (j+1) = k j / 2 := by
      simp only [k, pow_succ]
      field_simp
    have hkpos : 0 ≤ k j := by dsimp [k]; positivity
    rw [hknext] at hz
    change vM z < k j
    exact lt_of_lt_of_le hz (by nlinarith)
  have hStrip : ∀ j < J, S j = A j \ A (j+1) := by
    intro j _
    ext z
    simp only [Set.mem_sdiff]
    constructor
    · rintro ⟨hlow, hhigh⟩
      exact ⟨hhigh, not_lt.mpr hlow⟩
    · rintro ⟨hhigh, hnotlow⟩
      exact ⟨le_of_not_gt hnotlow, hhigh⟩
  have hstep : ∀ j < J,
      (μ.real (A (j+1)))^(p.val/(p.val-1)) ≤
        C * (μ.real univ)^(1/(p.val-1)) * μ.real (A j \ A (j+1)) := by
    intro j hj
    have hInt := (Wiener.Resolutivity.Regularity.dr87_integrated_strip_step hn p y R a b k0 H G hR hab hk0
      hH hGpos J hJ v g hraw _hvnonneg hSlice hEnergy) j hj
    have hInt' :
        (k j / 2) * μ.real (A (j+1)) ≤
          H * ∫ z in S j, ‖g z‖ ∂μ ∧
        H * ∫ z in S j, ‖g z‖ ∂μ ≤
          H * (G * (k j)^p.val * μ.real univ)^(1/p.val) *
            (μ.real (S j))^((p.val-1)/p.val) := by
      simpa [S, k, A, μ] using hInt
    rw [hStrip j hj] at hInt'
    have hsource := hInt'.1.trans hInt'.2
    have hk : 0 < k j := by dsimp [k]; positivity
    have hrec := Wiener.Resolutivity.Regularity.dr87_level_step_algebra p.one_lt hH hGpos hk
      measureReal_nonneg measureReal_nonneg measureReal_nonneg hsource
    simpa only [C] using hrec
  have hDiffAE : ∀ j < J,
      (Abar j \ Abar (j+1)) =ᵐ[μ] (A j \ A (j+1)) := by
    intro j hj
    filter_upwards [hAbarAE j (by omega), hAbarAE (j+1) (by omega)] with z hz₀ hz₁
    apply propext
    change (Abar j z ∧ ¬ Abar (j+1) z) ↔ (A j z ∧ ¬ A (j+1) z)
    rw [hz₀, hz₁]
  have hDiffMeasure : ∀ j < J,
      μ.real (Abar j \ Abar (j+1)) = μ.real (A j \ A (j+1)) := by
    intro j hj
    unfold Measure.real
    congr 1
    exact measure_congr (hDiffAE j hj)
  have hstepBar : ∀ j < J,
      (μ.real (Abar (j+1)))^(p.val/(p.val-1)) ≤
        C * (μ.real univ)^(1/(p.val-1)) * μ.real (Abar j \ Abar (j+1)) := by
    intro j hj
    rw [hAmeasure (j+1) (by omega), hDiffMeasure j hj]
    exact hstep j hj
  have hTelBar := @PParabolic.Regularity.Internal.Resolutivity.Regularity.nested_level_telescoping (PParabolic.Space n × ℝ) _ μ hμfinite Abar J
    p.val C p.one_lt (by dsimp [C]; positivity) hJ hAmeas hAbarMono hstepBar
  have hTel : (J:ℝ) * (μ.real (A J))^(p.val/(p.val-1)) ≤
      C * (μ.real univ)^(p.val/(p.val-1)) := by
    rw [← hAmeasure J le_rfl]
    exact hTelBar
  have hFinalBar := PParabolic.Regularity.Internal.Resolutivity.Regularity.normalize_level_power p.one_lt (by dsimp [C]; positivity)
    hQpos measureReal_nonneg hJ hTelBar
  have hFinal : μ.real (A J) ≤ (C/(J:ℝ))^((p.val-1)/p.val) * μ.real univ := by
    have hdiv := (div_le_iff₀ hQpos).1 hFinalBar
    rw [hAmeasure J le_rfl] at hdiv
    exact hdiv
  exact ⟨hstep, hTel, hFinal⟩

/-- For a nonnegative finite-energy function, assuming the slice strip bound
(`hSlice`) and truncated-gradient energy bounds (`hEnergy`), the truncation and
strip estimates give the powered recurrence and telescoping conclusion. -/
private theorem dr87_step1 {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (y : PParabolic.Space n) (R a b k0 H G : ℝ) (hR : 0 < R) (hab : a < b)
    (hk0 : 0 < k0) (hH : 0 < H) (hGpos : 0 < G) (J : ℕ) (hJ : 0 < J)
    (v : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hraw : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (PParabolic.spaceTimeCylinder (Metric.ball y R) a b) v g)
    (hvnonneg : ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder (Metric.ball y R) a b), 0 ≤ v z)
    (hSlice : ∀ j < J, ∀ᵐ t ∂volume.restrict (Ioo a b),
      (k0 / (2:ℝ)^j / 2) * (PParabolic.FunctionSpaces.spatialMeasure (Metric.ball y R)).real
          {x | v (x,t) < k0 / (2:ℝ)^(j+1)} ≤
        H * ∫ x in {x | k0 / (2:ℝ)^(j+1) ≤ v (x,t) ∧
            v (x,t) < k0 / (2:ℝ)^j}, ‖g (x,t)‖ ∂PParabolic.FunctionSpaces.spatialMeasure (Metric.ball y R))
    (hEnergy : ∀ j < J,
      Integrable (fun z => ‖(if v z < k0 / (2:ℝ)^j then -g z else 0)‖ ^ p.val)
        (volume.restrict (PParabolic.spaceTimeCylinder (Metric.ball y R) a b)) ∧
      (∫ z, ‖(if v z < k0 / (2:ℝ)^j then -g z else 0)‖ ^ p.val
        ∂volume.restrict (PParabolic.spaceTimeCylinder (Metric.ball y R) a b)) ≤
        G * (k0 / (2:ℝ)^j)^p.val *
          (volume.restrict (PParabolic.spaceTimeCylinder (Metric.ball y R) a b)).real univ) :
    ((let r : ℕ → ℝ := fun m => R - min (R/4) (1/((m:ℝ)+1));
      (∀ m, 0 < r m ∧ r m < R) ∧
        (⋃ m, Metric.ball y (r m)) = Metric.ball y R ∧
        ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ m,
          MemLp (fun x => v (x,t)) p.q (PParabolic.FunctionSpaces.spatialMeasure (Metric.ball y (r m))) ∧
          MemLp (fun x => g (x,t)) p.q (PParabolic.FunctionSpaces.spatialMeasure (Metric.ball y (r m))) ∧
          PParabolic.FunctionSpaces.HasWeakGradientOn (Metric.ball y (r m)) (fun x => v (x,t))
            (fun x i => g (x,t) i)) ∧
    PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p
      (PParabolic.spaceTimeCylinder (Metric.ball y R) a b) v ∧
    PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
      (PParabolic.spaceTimeCylinder (Metric.ball y R) a b) v g ∧
    (∀ j ≤ J,
      PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (PParabolic.spaceTimeCylinder (Metric.ball y R) a b)
        (fun z => max (k0 / (2:ℝ)^j - v z) 0)
        (fun z => if v z < k0 / (2:ℝ)^j then -g z else 0)) ∧
    (∀ j ≤ J, ∀ c : ℝ,
      ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder (Metric.ball y R) a b),
        v z = c → g z = 0) ∧
    (∀ j < J,
      {z | k0 / (2:ℝ)^(j+1) ≤ v z ∧ v z < k0 / (2:ℝ)^j} =
        {z | v z < k0 / (2:ℝ)^j} \ {z | v z < k0 / (2:ℝ)^(j+1)}) ∧
    (∀ j < J,
      PParabolic.spaceTimeCylinder (Metric.ball y R) a b ∩
        {z | k0 / (2:ℝ)^(j+1) ≤ v z ∧ v z < k0 / (2:ℝ)^j} =
      (PParabolic.spaceTimeCylinder (Metric.ball y R) a b ∩ {z | v z < k0 / (2:ℝ)^j}) \
        (PParabolic.spaceTimeCylinder (Metric.ball y R) a b ∩ {z | v z < k0 / (2:ℝ)^(j+1)})) ∧
    (∀ j < J, ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder (Metric.ball y R) a b),
      k0 / (2:ℝ)^(j+1) ≤ v z ∧ v z < k0 / (2:ℝ)^j →
        ‖g z‖ = ‖if v z < k0 / (2:ℝ)^j then -g z else 0‖) ∧
    (∀ j < J,
      (k0 / (2:ℝ)^j / 2) *
        (volume.restrict (PParabolic.spaceTimeCylinder (Metric.ball y R) a b)).real
          {z | v z < k0 / (2:ℝ)^(j+1)} ≤
        H * ∫ z in {z | k0 / (2:ℝ)^(j+1) ≤ v z ∧ v z < k0 / (2:ℝ)^j},
          ‖g z‖ ∂volume.restrict (PParabolic.spaceTimeCylinder (Metric.ball y R) a b) ∧
      H * ∫ z in {z | k0 / (2:ℝ)^(j+1) ≤ v z ∧ v z < k0 / (2:ℝ)^j},
          ‖g z‖ ∂volume.restrict (PParabolic.spaceTimeCylinder (Metric.ball y R) a b) ≤
        H * (G * (k0 / (2:ℝ)^j)^p.val *
          (volume.restrict (PParabolic.spaceTimeCylinder (Metric.ball y R) a b)).real univ)^(1/p.val) *
          ((volume.restrict (PParabolic.spaceTimeCylinder (Metric.ball y R) a b)).real
            {z | k0 / (2:ℝ)^(j+1) ≤ v z ∧ v z < k0 / (2:ℝ)^j})^((p.val-1)/p.val)) ∧
    ∀ j < J,
      (k0 / (2:ℝ)^j / 2) *
        (volume.restrict (PParabolic.spaceTimeCylinder (Metric.ball y R) a b)).real
          {z | v z < k0 / (2:ℝ)^(j+1)} ≤
        H * (G * (k0 / (2:ℝ)^j)^p.val *
          (volume.restrict (PParabolic.spaceTimeCylinder (Metric.ball y R) a b)).real univ)^(1/p.val) *
          ((volume.restrict (PParabolic.spaceTimeCylinder (Metric.ball y R) a b)).real
            ({z | v z < k0 / (2:ℝ)^j} \ {z | v z < k0 / (2:ℝ)^(j+1)}))^((p.val-1)/p.val)) ∧
    (let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (Metric.ball y R) a b
    let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict Q
    let k : ℕ → ℝ := fun j => k0 / (2:ℝ)^j
    let A : ℕ → Set (PParabolic.Space n × ℝ) := fun j => {z | v z < k j}
    let C : ℝ := (2*H)^(p.val/(p.val-1)) * G^(1/(p.val-1))
    (∀ j < J, (μ.real (A (j+1)))^(p.val/(p.val-1)) ≤
      C * (μ.real univ)^(1/(p.val-1)) * μ.real (A j \ A (j+1))) ∧
    ((J:ℝ) * (μ.real (A J))^(p.val/(p.val-1)) ≤
      C * (μ.real univ)^(p.val/(p.val-1))) ∧
    μ.real (A J) ≤ (C/(J:ℝ))^((p.val-1)/p.val) * μ.real univ) := by
  exact ⟨dr87_step1_claim1 hn p y R a b k0 H G hR hab hk0 hH hGpos
      J hJ v g hraw hvnonneg hSlice hEnergy,
    PParabolic.Regularity.Internal.Resolutivity.Regularity.dr87_step1_claim2 hn p y R a b k0 H G hR hab hk0 hH hGpos
      J hJ v g hraw hvnonneg hSlice hEnergy⟩

/-- Assuming the slice strip bound (`hSlice`) and truncated-gradient energy
bounds (`hEnergy`), the strip estimate bounds the terminal low-level set on the
original cylinder. -/
theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr87_complete {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (y : PParabolic.Space n) (R a b k0 H G : ℝ) (hR : 0 < R) (hab : a < b)
    (hk0 : 0 < k0) (hH : 0 < H) (hGpos : 0 < G) (J : ℕ) (hJ : 0 < J)
    (v : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hraw : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (PParabolic.spaceTimeCylinder (Metric.ball y R) a b) v g)
    (hvnonneg : ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder (Metric.ball y R) a b), 0 ≤ v z)
    (hSlice : ∀ j < J, ∀ᵐ t ∂volume.restrict (Ioo a b),
      (k0 / (2:ℝ)^j / 2) * (PParabolic.FunctionSpaces.spatialMeasure (Metric.ball y R)).real
          {x | v (x,t) < k0 / (2:ℝ)^(j+1)} ≤
        H * ∫ x in {x | k0 / (2:ℝ)^(j+1) ≤ v (x,t) ∧
            v (x,t) < k0 / (2:ℝ)^j}, ‖g (x,t)‖ ∂PParabolic.FunctionSpaces.spatialMeasure (Metric.ball y R))
    (hEnergy : ∀ j < J,
      Integrable (fun z => ‖(if v z < k0 / (2:ℝ)^j then -g z else 0)‖ ^ p.val)
        (volume.restrict (PParabolic.spaceTimeCylinder (Metric.ball y R) a b)) ∧
      (∫ z, ‖(if v z < k0 / (2:ℝ)^j then -g z else 0)‖ ^ p.val
        ∂volume.restrict (PParabolic.spaceTimeCylinder (Metric.ball y R) a b)) ≤
        G * (k0 / (2:ℝ)^j)^p.val *
          (volume.restrict (PParabolic.spaceTimeCylinder (Metric.ball y R) a b)).real univ) :
    let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (Metric.ball y R) a b
    let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict Q
    let k : ℕ → ℝ := fun j => k0 / (2:ℝ)^j
    let C : ℝ := (2*H)^(p.val/(p.val-1)) * G^(1/(p.val-1))
    μ.real (Q ∩ {z | v z < k J}) ≤
      (C/(J:ℝ))^((p.val-1)/p.val) * μ.real univ := by
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (Metric.ball y R) a b
  let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict Q
  let k : ℕ → ℝ := fun j => k0 / (2:ℝ)^j
  let A : ℕ → Set (PParabolic.Space n × ℝ) := fun j => {z | v z < k j}
  let C : ℝ := (2*H)^(p.val/(p.val-1)) * G^(1/(p.val-1))
  have hfinal := (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr87_step1_claim2 hn p y R a b k0 H G hR hab hk0 hH hGpos J hJ
    v g hraw hvnonneg hSlice hEnergy).2.2
  have hQmeas : MeasurableSet Q := by
    dsimp [Q, PParabolic.spaceTimeCylinder]
    exact Metric.isOpen_ball.measurableSet.prod isOpen_Ioo.measurableSet
  have hsource : μ.real (Q ∩ {z | v z < k J}) = μ.real {z | v z < k J} := by
    dsimp [μ]
    exact Wiener.Resolutivity.Regularity.dr87_restricted_measure_inter volume Q {z | v z < k J} hQmeas
  change μ.real (Q ∩ {z | v z < k J}) ≤
    (C/(J:ℝ))^((p.val-1)/p.val) * μ.real univ
  rw [hsource]
  exact hfinal

end Wiener.Resolutivity.Regularity
