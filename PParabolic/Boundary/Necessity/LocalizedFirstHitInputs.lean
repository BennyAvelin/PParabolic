/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.GrowthShortTime
public import PParabolic.Regularity.Upper.Continuous.Degenerate.Exhaustion
import PParabolic.Boundary.Necessity.ContinuousLocalL1Trace
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open MeasureTheory Set Filter Wiener
open scoped ENNReal Topology

/-- The normalized mass has a uniform large-radius bound for the actual source. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.bounded_source_normalized_mass_tail {n : ℕ} (p M : ℝ) (_hp : 2 < p)
    (_hM : 0 ≤ M) (U : PParabolic.Space n × ℝ → ℝ) (hU : Continuous U)
    (hU0 : ∀ z, 0 ≤ U z) (hUM : ∀ z, U z ≤ M) :
    ∀ (t R : ℝ), 0 < R →
      0 ≤ R ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) * ∫ x in PParabolic.euclideanBall R, U (x,t) ∧
      R ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) * ∫ x in PParabolic.euclideanBall R, U (x,t) ≤
        M * (volume (PParabolic.euclideanBall (n := n) 1)).toReal *
          R ^ ((n : ℝ) - PParabolic.Capacity.Internal.Necessity.growthNu n p) := by
  intro t R hR
  let μ : Measure (PParabolic.Space n) := volume.restrict (PParabolic.euclideanBall R)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (PParabolic.Analysis.isBounded_euclideanBall (n := n) R).measure_lt_top.ne
  have hcont : Continuous (fun x : PParabolic.Space n => U (x,t)) :=
    hU.comp (continuous_id.prodMk continuous_const)
  have hint : Integrable (fun x : PParabolic.Space n => U (x,t)) μ := by
    have hc : IntegrableOn (fun x : PParabolic.Space n => U (x,t)) (closure (PParabolic.euclideanBall R)) volume :=
      hcont.continuousOn.integrableOn_compact
        (PParabolic.Analysis.isBounded_euclideanBall (n := n) R).isCompact_closure
    exact hc.mono_set subset_closure
  have hmass0 : 0 ≤ ∫ x in PParabolic.euclideanBall R, U (x,t) :=
    integral_nonneg (fun x => hU0 (x,t))
  have hmass : (∫ x in PParabolic.euclideanBall R, U (x,t)) ≤
      M * (volume (PParabolic.euclideanBall (n := n) R)).toReal := by
    have hh := integral_mono_ae hint (integrable_const M)
      (Filter.Eventually.of_forall (fun x => hUM (x,t)))
    simpa [μ, integral_const, smul_eq_mul, Measure.real, mul_comm] using hh
  have hvol := PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.physicalBall_volume_toReal
    (0 : PParabolic.Space n) hR
  rw [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] at hvol
  have hpow : R ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) * R ^ n =
      R ^ ((n : ℝ)-PParabolic.Capacity.Internal.Necessity.growthNu n p) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hR]
    congr 1
    ring
  refine ⟨mul_nonneg (Real.rpow_nonneg hR.le _) hmass0, ?_⟩
  calc
    _ ≤ R ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) *
      (M * (volume (PParabolic.euclideanBall (n := n) R)).toReal) :=
      mul_le_mul_of_nonneg_left hmass (Real.rpow_nonneg hR.le _)
    _ = _ := by rw [hvol]; calc
      _ = M * (volume (PParabolic.euclideanBall (n := n) 1)).toReal *
          (R ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) * R ^ n) := by ring
      _ = _ := by rw [hpow]

/-- The bound tends to zero uniformly over all source times. -/
private theorem bounded_source_uniform_large_radius {n : ℕ} (p M : ℝ) (hp : 2 < p)
    (hM : 0 ≤ M) (U : PParabolic.Space n × ℝ → ℝ) (hU : Continuous U)
    (hU0 : ∀ z, 0 ≤ U z) (hUM : ∀ z, U z ≤ M) :
    (Tendsto (fun R : ℝ => M * (volume (PParabolic.euclideanBall (n := n) 1)).toReal *
      R ^ ((n : ℝ)-PParabolic.Capacity.Internal.Necessity.growthNu n p)) atTop (𝓝 0)) ∧
    ∀ η : ℝ, 0 < η → ∃ L : ℝ, 0 < L ∧ ∀ (t R : ℝ), L ≤ R →
      R ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) * ∫ x in PParabolic.euclideanBall R, U (x,t) < η := by
  have hγ : 0 < PParabolic.Capacity.Internal.Necessity.growthNu n p - (n : ℝ) := by
    rw [(PParabolic.Capacity.Internal.Necessity.growth_parameters_and_norm n p hp).1]
    have hd : 0 < p / (p-2) := div_pos (by linarith) (sub_pos.mpr hp)
    linarith
  have hlim : Tendsto (fun R : ℝ => M * (volume (PParabolic.euclideanBall (n := n) 1)).toReal *
      R ^ ((n : ℝ)-PParabolic.Capacity.Internal.Necessity.growthNu n p)) atTop (𝓝 0) := by
    have hh := (tendsto_rpow_neg_atTop hγ).const_mul
      (M * (volume (PParabolic.euclideanBall (n := n) 1)).toReal)
    simpa only [neg_sub, mul_zero] using hh
  refine ⟨hlim, ?_⟩
  intro η hη
  have he := hlim.eventually (Iio_mem_nhds hη)
  obtain ⟨L,hL⟩ := eventually_atTop.mp he
  refine ⟨max L 1, lt_of_lt_of_le (by norm_num) (le_max_right _ _), ?_⟩
  intro t R hR
  have hR0 : 0 < R := lt_of_lt_of_le (lt_of_lt_of_le (by norm_num) (le_max_right L 1)) hR
  have ht := (PParabolic.Boundary.Internal.Necessity.bounded_source_normalized_mass_tail p M hp hM U hU hU0 hUM t R hR0).2
  have hupper := hL R ((le_max_left L 1).trans hR)
  exact ht.trans_lt hupper

/-- Local L¹ differences control all normalized radii in a finite range. -/
private theorem localized_normalized_mass_difference {n : ℕ} (p ρ L : ℝ)
    (hp : 2 < p) (hρ : 0 < ρ) (U : PParabolic.Space n × ℝ → ℝ) (hU : Continuous U)
    (s t r : ℝ) (hrρ : ρ ≤ r) (hrL : r ≤ L) :
    |r ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) * (∫ x in PParabolic.euclideanBall r, U (x,s)) -
      r ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) * (∫ x in PParabolic.euclideanBall r, U (x,t))| ≤
      ρ ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) * ∫ x in PParabolic.euclideanBall L, |U (x,s)-U (x,t)| := by
  have hν : 0 ≤ PParabolic.Capacity.Internal.Necessity.growthNu n p := by
    rw [(PParabolic.Capacity.Internal.Necessity.growth_parameters_and_norm n p hp).1]
    positivity
  have hr : 0 < r := hρ.trans_le hrρ
  have hcont (t : ℝ) : Continuous (fun x : PParabolic.Space n => U (x,t)) :=
    hU.comp (continuous_id.prodMk continuous_const)
  have hint (t : ℝ) : IntegrableOn (fun x : PParabolic.Space n => U (x,t)) (PParabolic.euclideanBall L) volume := by
    have hi : IntegrableOn (fun x : PParabolic.Space n => U (x,t)) (closure (PParabolic.euclideanBall L)) volume :=
      (hcont t).continuousOn.integrableOn_compact
        (PParabolic.Analysis.isBounded_euclideanBall (n := n) L).isCompact_closure
    exact hi.mono_set subset_closure
  have hsub : PParabolic.euclideanBall (n := n) r ⊆ PParabolic.euclideanBall L := by
    intro x hx
    exact lt_of_lt_of_le hx hrL
  have hdiff := (hint s).sub (hint t)
  have habs : IntegrableOn (fun x => |U (x,s)-U (x,t)|) (PParabolic.euclideanBall L) volume := hdiff.norm
  have hmono : (∫ x in PParabolic.euclideanBall r, |U (x,s)-U (x,t)|) ≤
      ∫ x in PParabolic.euclideanBall L, |U (x,s)-U (x,t)| :=
    setIntegral_mono_set habs (Filter.Eventually.of_forall (fun x => abs_nonneg _))
      (Filter.Eventually.of_forall (fun _ hx => hsub hx))
  have hsmall : (∫ x in PParabolic.euclideanBall L, |U (x,s)-U (x,t)|) ≥ 0 :=
    integral_nonneg (fun _ => abs_nonneg _)
  have hweight : r ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) ≤ ρ ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) :=
    Real.rpow_le_rpow_of_nonpos hρ hrρ (neg_nonpos.mpr hν)
  rw [← mul_sub, abs_mul, abs_of_nonneg (Real.rpow_nonneg hr.le _),
    ← integral_sub ((hint s).mono_set hsub) ((hint t).mono_set hsub)]
  calc
    _ ≤ r ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) * (∫ x in PParabolic.euclideanBall r, |U (x,s)-U (x,t)|) :=
      mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (Real.rpow_nonneg hr.le _)
    _ ≤ r ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) * (∫ x in PParabolic.euclideanBall L, |U (x,s)-U (x,t)|) :=
      mul_le_mul_of_nonneg_left hmono (Real.rpow_nonneg hr.le _)
    _ ≤ _ := mul_le_mul_of_nonneg_right hweight hsmall

/-- On each bounded spatial ball the original continuous slices vary in L¹. -/
private theorem source_local_slice_difference_tendsto {n : ℕ}
    (U : PParabolic.Space n × ℝ → ℝ) (hU : Continuous U) (L t : ℝ) :
    Tendsto (fun s : ℝ => ∫ x in PParabolic.euclideanBall L, |U (x,s)-U (x,t)|) (𝓝 t) (𝓝 0) := by
  let V : PParabolic.Space n × ℝ → ℝ := fun y => |U y - U (y.1,t)|
  have hV : Continuous V := (hU.sub (hU.comp (continuous_fst.prodMk continuous_const))).abs
  have hh := PParabolic.Regularity.Internal.LocalEnergy.Weak.continuousOn_integral_compact_cylinder
    (U := PParabolic.euclideanBall (n := n) L) (u := V) (a := t-1) (c := t+1)
    (PParabolic.Analysis.isBounded_euclideanBall (n := n) L).isCompact_closure
    (PParabolic.Analysis.isOpen_euclideanBall L).measurableSet hV.continuousOn
  have hmem : Icc (t-1) (t+1) ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have hat := (hh t ⟨by linarith,by linarith⟩).continuousAt hmem
  have hz : (∫ x in PParabolic.euclideanBall L, V (x,t)) = 0 := by simp [V]
  simpa only [V, hz] using hat.tendsto

/-- Restricted growth norms are finite and continuous without a global L¹ path. -/
private theorem bounded_source_restricted_growth_continuous {n : ℕ} (p ρ M : ℝ)
    (hp : 2 < p) (hρ : 0 < ρ) (hM : 0 ≤ M)
    (U : PParabolic.Space n × ℝ → ℝ) (hU : Continuous U)
    (hU0 : ∀ z, 0 ≤ U z) (hUM : ∀ z, U z ≤ M) :
    let A := fun t : ℝ => Set.range (fun r : {r : ℝ // ρ ≤ r} =>
      r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) * ∫ x in PParabolic.euclideanBall r.val, U (x,t))
    (∀ t, BddAbove (A t)) ∧ Continuous (fun t => sSup (A t)) := by
  let F := fun (t : ℝ) (r : {r : ℝ // ρ ≤ r}) =>
    r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) * ∫ x in PParabolic.euclideanBall r.val, U (x,t)
  let A := fun t => Set.range (F t)
  let N := fun t => sSup (A t)
  have hγ : 0 < PParabolic.Capacity.Internal.Necessity.growthNu n p - (n : ℝ) := by
    rw [(PParabolic.Capacity.Internal.Necessity.growth_parameters_and_norm n p hp).1]
    have hd : 0 < p / (p-2) := div_pos (by linarith) (sub_pos.mpr hp)
    linarith
  have hcoef : 0 ≤ M * (volume (PParabolic.euclideanBall (n := n) 1)).toReal :=
    mul_nonneg hM ENNReal.toReal_nonneg
  have hnonneg (t : ℝ) (r : {r : ℝ // ρ ≤ r}) : 0 ≤ F t r :=
    (PParabolic.Boundary.Internal.Necessity.bounded_source_normalized_mass_tail p M hp hM U hU hU0 hUM t r.val
      (hρ.trans_le r.property)).1
  have hbounded (t : ℝ) : BddAbove (A t) := by
    refine ⟨M * (volume (PParabolic.euclideanBall (n := n) 1)).toReal *
      ρ ^ ((n : ℝ)-PParabolic.Capacity.Internal.Necessity.growthNu n p), ?_⟩
    rintro _ ⟨r,rfl⟩
    have hb := (PParabolic.Boundary.Internal.Necessity.bounded_source_normalized_mass_tail p M hp hM U hU hU0 hUM t r.val
      (hρ.trans_le r.property)).2
    exact hb.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hρ r.property (by linarith)) hcoef)
  have hmem (t : ℝ) (r : {r : ℝ // ρ ≤ r}) : F t r ≤ N t :=
    le_csSup (hbounded t) ⟨r,rfl⟩
  have hcontinuous : Continuous N := by
    apply continuous_iff_continuousAt.mpr
    intro t
    apply Metric.tendsto_nhds.mpr
    intro η hη
    obtain ⟨L,hL,hlarge⟩ := (bounded_source_uniform_large_radius p M hp hM U hU hU0 hUM).2
      (η/3) (by linarith)
    have hlim := (source_local_slice_difference_tendsto U hU L t).const_mul (ρ ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p))
    simp only [mul_zero] at hlim
    have hev : ∀ᶠ s in 𝓝 t,
        ρ ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) * ∫ x in PParabolic.euclideanBall L, |U (x,s)-U (x,t)| < η/3 := by
      exact hlim.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < η/3))
    filter_upwards [hev] with s hs
    have hdir (a b : ℝ) (hsab : ∀ r : {r : ℝ // ρ ≤ r}, F a r ≤ F b r + η/3) :
        N a ≤ N b + η/3 := by
      let : Nonempty {r : ℝ // ρ ≤ r} := ⟨⟨ρ, le_rfl⟩⟩
      apply csSup_le (Set.range_nonempty (F a))
      rintro _ ⟨r,rfl⟩
      have h := hmem b r
      have hh := hsab r
      linarith
    have hpoint : ∀ r : {r : ℝ // ρ ≤ r},
        F s r ≤ F t r + η/3 ∧ F t r ≤ F s r + η/3 := by
      intro r
      by_cases hr : r.val ≤ L
      · have hd := localized_normalized_mass_difference p ρ L hp hρ U hU s t r.val r.property hr
        have hd' := hd.trans_lt hs
        exact ⟨by have := (abs_lt.mp hd').2; linarith,
          by have := (abs_lt.mp hd').1; linarith⟩
      · have hrL : L ≤ r.val := le_of_not_ge hr
        have hs' := hlarge s r.val hrL
        have ht' := hlarge t r.val hrL
        exact ⟨by linarith [hnonneg t r], by linarith [hnonneg s r]⟩
    have h1 := hdir s t (fun r => (hpoint r).1)
    have h2 := hdir t s (fun r => (hpoint r).2)
    rw [Real.dist_eq]
    apply abs_lt.mpr
    constructor <;> linarith
  exact ⟨hbounded,hcontinuous⟩

/-- The localized growth norm and its running maximum are continuous. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.bounded_source_restricted_growth_and_running_max {n : ℕ} {b T : ℝ}
    (hbt : b < T) (p ρ M : ℝ) (hp : 2 < p) (hρ : 0 < ρ) (hM : 0 ≤ M)
    (U : PParabolic.Space n × ℝ → ℝ) (hU : Continuous U)
    (hU0 : ∀ z, 0 ≤ U z) (hUM : ∀ z, U z ≤ M) :
    let A := fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T =>
      Set.range (fun r : {r : ℝ // ρ ≤ r} =>
        r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) * ∫ x in PParabolic.euclideanBall r.val, U (x,t.val))
    let N := fun t => sSup (A t)
    let Mρ := fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T => sSup (N '' {s : PParabolic.FunctionSpaces.Evolution.ClosedTime b T | s.val ≤ t.val})
    (∀ t, BddAbove (A t)) ∧ Continuous N ∧
      (∀ t, ∃ s : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val ∧ Mρ t = N s) ∧ Continuous Mρ := by
  obtain ⟨hb,hc⟩ := Wiener.Necessity.bounded_source_restricted_growth_continuous p ρ M hp hρ hM U hU hU0 hUM
  let N : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ℝ) := ⟨fun t =>
    sSup (Set.range (fun r : {r : ℝ // ρ ≤ r} =>
      r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) * ∫ x in PParabolic.euclideanBall r.val, U (x,t.val))),
    hc.comp continuous_subtype_val⟩
  have hmax := PParabolic.Boundary.Internal.Necessity.continuous_running_max hbt N
  exact ⟨fun t => hb t.val,N.continuous,hmax.1,hmax.2⟩

open Evolution

private theorem continuous_Icc_hit {b T y : ℝ} (hT : 0 < T)
    (g : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+T), ℝ))
    (hlo : g (PParabolic.FunctionSpaces.Evolution.initialTime (by linarith : b < b+T)) ≤ y)
    (hhi : y ≤ g (PParabolic.FunctionSpaces.Evolution.terminalTime (by linarith : b < b+T))) :
    ∃ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+T), g t = y := by
  let clamp : ℝ → ℝ := fun x => max b (min x (b+T))
  have hc : Continuous clamp := continuous_const.max
    (continuous_id.min continuous_const)
  have hmk (x : ℝ) (hx : x ∈ Icc b (b+T)) : clamp x = x := by
    simp only [clamp, min_eq_left hx.2, max_eq_right hx.1]
  let ext : ℝ → PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+T) := fun x =>
    ⟨clamp x, le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hext : Continuous ext := hc.subtype_mk _
  let f : ℝ → ℝ := fun x => g (ext x)
  have hf : Continuous f := g.continuous.comp hext
  have ha : f b = g (PParabolic.FunctionSpaces.Evolution.initialTime (by linarith : b < b+T)) := by
    apply congrArg g
    apply Subtype.ext
    exact hmk b ⟨le_rfl, by linarith⟩
  have hb : f (b+T) = g (PParabolic.FunctionSpaces.Evolution.terminalTime (by linarith : b < b+T)) := by
    apply congrArg g
    apply Subtype.ext
    exact hmk (b+T) ⟨by linarith, le_rfl⟩
  have hy : y ∈ Icc (f b) (f (b+T)) := by rw [ha, hb]; exact ⟨hlo, hhi⟩
  obtain ⟨x, hx, hfx⟩ := (intermediate_value_Icc (by linarith : b ≤ b+T) hf.continuousOn) hy
  refine ⟨⟨x, hx.1, hx.2⟩, ?_⟩
  have heq : ext x = ⟨x, hx.1, hx.2⟩ := by
    apply Subtype.ext
    exact hmk x hx
  simpa only [f, heq] using hfx

private theorem zero_of_local_bootstrap {b T c C L ν a : ℝ}
    (hT : 0 < T) (hc : 0 < c) (hC : 0 < C) (hν : 0 < ν)
    (ha : 0 < a)
    (M : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+T), ℝ))
    (hM0 : M (PParabolic.FunctionSpaces.Evolution.initialTime (by linarith : b < b+T)) = 0)
    (hMnonneg : ∀ t, 0 ≤ M t)
    (hMmono : ∀ s t, s.val ≤ t.val → M s ≤ M t)
    (hboot : ∀ t, T*(M t)^a ≤ c →
      M t ≤ C*T^(1/L)*M t^(1+1/ν)) :
    ∀ t, M t = 0 := by
  intro t
  by_contra hnot
  have htpos : 0 < M t := lt_of_le_of_ne (hMnonneg t) (Ne.symm hnot)
  let d₁ := (c/(2*T))^(1/a)
  let d₂ := (1/(2*C*T^(1/L)))^ν
  let d := min d₁ d₂
  have hbase₁ : 0 < c/(2*T) := by positivity
  have hbase₂ : 0 < 1/(2*C*T^(1/L)) := by positivity
  have hd₁ : 0 < d₁ := Real.rpow_pos_of_pos hbase₁ _
  have hd₂ : 0 < d₂ := Real.rpow_pos_of_pos hbase₂ _
  have hd : 0 < d := by dsimp [d]; exact lt_min hd₁ hd₂
  have hd₁pow : d₁^a = c/(2*T) := by
    dsimp [d₁]
    rw [← Real.rpow_mul hbase₁.le]
    have hexp : 1/a*a = (1:ℝ) := by field_simp
    rw [hexp, Real.rpow_one]
  have hd₂pow : d₂^(1/ν) = 1/(2*C*T^(1/L)) := by
    dsimp [d₂]
    rw [← Real.rpow_mul hbase₂.le]
    have hexp : ν*(1/ν) = (1:ℝ) := by field_simp
    rw [hexp, Real.rpow_one]
  let m := min (M t) d
  have hmpos : 0 < m := by dsimp [m]; exact lt_min htpos hd
  have hmleM : m ≤ M t := min_le_left _ _
  have hmled : m ≤ d := min_le_right _ _
  have hstart : M (PParabolic.FunctionSpaces.Evolution.initialTime (by linarith : b < b+T)) ≤ m := by
    rw [hM0]
    exact le_of_lt hmpos
  have hend : m ≤ M (PParabolic.FunctionSpaces.Evolution.terminalTime (by linarith : b < b+T)) :=
    hmleM.trans (hMmono t (PParabolic.FunctionSpaces.Evolution.terminalTime (by linarith : b < b+T)) t.property.2)
  obtain ⟨s, hMs⟩ := continuous_Icc_hit hT M hstart hend
  have hMsmall : M s ≤ d₁ := by rw [hMs]; exact hmled.trans (min_le_left _ _)
  have hpowM : (M s)^a ≤ d₁^a := Real.rpow_le_rpow (hMnonneg s) hMsmall ha.le
  have hsmall : T*(M s)^a ≤ c := by
    calc
      T*(M s)^a ≤ T*d₁^a := mul_le_mul_of_nonneg_left hpowM hT.le
      _ = c/2 := by rw [hd₁pow]; field_simp
      _ ≤ c := by linarith
  have hboot' := hboot s hsmall
  have hmEq : M s = m := hMs
  have hpowm : (M s)^(1+1/ν) = M s * (M s)^(1/ν) := by
    rw [Real.rpow_add (lt_of_lt_of_eq hmpos (hmEq.symm : m = M s)), Real.rpow_one]
  have hMpos : 0 < M s := by rw [hMs]; exact hmpos
  have hpowbound : (M s)^(1/ν) ≤ d₂^(1/ν) := by
    rw [hMs]
    exact Real.rpow_le_rpow hmpos.le (hmled.trans (min_le_right _ _))
      (one_div_nonneg.mpr hν.le)
  have hcoeff : C*T^(1/L)*(M s)^(1/ν) ≤ 1/2 := by
    calc
      C*T^(1/L)*(M s)^(1/ν) ≤ C*T^(1/L)*d₂^(1/ν) :=
        mul_le_mul_of_nonneg_left hpowbound (mul_nonneg hC.le (Real.rpow_nonneg hT.le _))
      _ = 1/2 := by rw [hd₂pow]; field_simp
  have hcontr : M s ≤ C*T^(1/L)*(M s*(M s)^(1/ν)) := by
    simpa only [hpowm] using hboot'
  have hfinal : M s ≤ M s / 2 := by
    calc
      M s ≤ C*T^(1/L)*(M s*(M s)^(1/ν)) := hcontr
      _ = M s*(C*T^(1/L)*(M s)^(1/ν)) := by ring
      _ ≤ M s*(1/2) := mul_le_mul_of_nonneg_left hcoeff (hMnonneg s)
      _ = M s/2 := by ring
  linarith [hMs, hmpos]

end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open MeasureTheory Set Filter Wiener Evolution LocalEnergy.Weak
open scoped ENNReal Topology

/-- Zero-extend each actual finite-ball slice to obtain its local L¹ path. -/
private theorem continuous_source_ball_l1_path {n : ℕ} (R b T : ℝ) (_hbt : b < T)
    (U : PParabolic.Space n × ℝ → ℝ) (hU : Continuous U) (hU0 : ∀ z, 0 ≤ U z) :
    ∃ Q : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, Lp ℝ 1 (volume : Measure (PParabolic.Space n))),
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, (Q t : PParabolic.Space n → ℝ) =ᵐ[volume]
        (PParabolic.euclideanBall R).indicator (fun x => U (x,t.val))) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂volume, 0 ≤ Q t x) := by
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall R
  have hDm : MeasurableSet D := (PParabolic.Analysis.isOpen_euclideanBall R).measurableSet
  have hcD : IsCompact (closure D) := (PParabolic.Analysis.isBounded_euclideanBall (n := n) R).isCompact_closure
  have hmem (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) : MemLp (D.indicator (fun x => U (x,t.val))) 1 volume := by
    apply memLp_one_iff_integrable.mpr
    apply (integrable_indicator_iff hDm).mpr
    have hslice : Continuous (fun x : PParabolic.Space n => U (x,t.val)) :=
      hU.comp (continuous_id.prodMk continuous_const)
    exact (hslice.continuousOn.integrableOn_compact hcD).mono_set subset_closure
  let Qfun : PParabolic.FunctionSpaces.Evolution.ClosedTime b T → Lp ℝ 1 (volume : Measure (PParabolic.Space n)) :=
    fun t => (hmem t).toLp (D.indicator (fun x => U (x,t.val)))
  have hQc : Continuous Qfun := by
    apply continuous_iff_continuousAt.mpr
    intro t
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
      (fun s : PParabolic.FunctionSpaces.Evolution.ClosedTime b T => D.indicator (fun x => U (x,s.val))) hmem
      (D.indicator (fun x => U (x,t.val))) (hmem t)).mpr
    have hc : ContinuousOn U (closure D ×ˢ Icc b T) := hU.continuousOn
    have hh := PParabolic.Regularity.Internal.LocalEnergy.Weak.tendsto_eLpNorm_slice_compact_cylinder
      (U := D) (u := U) (a := b) (c := T) hcD hDm hc t.property
    have hv : Tendsto (fun s : PParabolic.FunctionSpaces.Evolution.ClosedTime b T => s.val) (𝓝 t) (𝓝[Icc b T] t.val) :=
      tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.continuousAt, Filter.Eventually.of_forall (fun s => s.property)⟩
    have hl := hh.comp hv
    have heq (s : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :
        D.indicator (fun x => U (x,s.val)) - D.indicator (fun x => U (x,t.val)) =
          D.indicator (fun x => U (x,s.val)-U (x,t.val)) := by
      exact (indicator_sub D (fun x : PParabolic.Space n => U (x,s.val))
        (fun x : PParabolic.Space n => U (x,t.val))).symm
    simp_rw [heq, eLpNorm_indicator_eq_eLpNorm_restrict hDm.nullMeasurableSet]
    exact hl
  let Q : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, Lp ℝ 1 (volume : Measure (PParabolic.Space n))) := ⟨Qfun,hQc⟩
  refine ⟨Q,?_,?_⟩
  · intro t
    exact (hmem t).coeFn_toLp
  · intro t
    filter_upwards [(hmem t).coeFn_toLp] with x hx
    change 0 ≤ ((hmem t).toLp (D.indicator (fun x => U (x,t.val))) : PParabolic.Space n → ℝ) x
    rw [hx]
    by_cases h : x ∈ D
    · rw [indicator_of_mem h]
      exact hU0 (x,t.val)
    · rw [indicator_of_notMem h]

/-- The source cutoff inequality from finite-ball energy and the actual slices. -/
private theorem exists_local_cutoff_mass_without_global_trace :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (p : PParabolic.Exponent) (R b T : ℝ),
      0 < R → b < T →
      ∀ (U f : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      (∀ a c : ℝ, a < c → PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p Set.univ a c U G) →
      PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p Set.univ b T U f G →
      MemLp f ⊤ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b T) →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b T, 0 ≤ f y) →
      Continuous U → (∀ z, 0 ≤ U z) →
      ∃ η : PParabolic.Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧
        tsupport η ⊆ PParabolic.euclideanBall (2*R) ∧ (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
        (∀ x ∈ PParabolic.euclideanBall R, η x = 1) ∧
        (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient η x‖ ≤ C/R) ∧
        (∫ x in PParabolic.euclideanBall R, U (x,T)) ≤
          (∫ x in PParabolic.euclideanBall (2*R), U (x,b)) +
          (∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (2*R)) b T) +
          C/R * ∫ y, ‖G y‖^(p.val-1) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (2*R)) b T := by
  obtain ⟨C,hC,HC⟩ := PParabolic.Boundary.Internal.Necessity.exists_raw_forced_cutoff_mass_constant
  refine ⟨C,hC,?_⟩
  intro n p R b T hR hbt U f G hlocal he hf hf0 hcont hU0
  let D := PParabolic.euclideanBall (n := n) (2*R)
  obtain ⟨Q,hQ,hQ0⟩ := continuous_source_ball_l1_path (2*R) b T hbt U hcont hU0
  have hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T U G := by
    have hlarge := hlocal (b-1) (T+1) (by linarith)
    exact hlarge.localEnergy D (PParabolic.Analysis.isOpen_euclideanBall _) (PParabolic.Analysis.isBounded_euclideanBall _).isCompact_closure
      (subset_univ _) b T (by linarith) hbt (by linarith)
  have hEd : PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p D b T U f G := he.restrict (subset_univ _) le_rfl le_rfl
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T ≤ PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b T :=
    PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (subset_univ _) Subset.rfl
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall (n := n) (2*R)).measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo b T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) :=
    inferInstanceAs (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure D).prod (volume.restrict (Ioo b T))))
  have hfd : MemLp f p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) :=
    (hf.mono_measure hμ).mono_exponent le_top
  have hfd0 : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 0 ≤ f y := ae_mono hμ hf0
  have hQlocal : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (Q (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => U (x,t.val) := by
    filter_upwards [ae_of_all (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) (fun t => ae_mono Measure.restrict_le_self (hQ (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))] with t ht
    filter_upwards [ht, ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall (2*R)).measurableSet] with x hx hxD
    rw [hx, indicator_of_mem hxD]
    rfl
  obtain ⟨η,hη,hηc,hηs,hη01,hηone,hηg,hmass⟩ :=
    HC n p R hR b T hbt U f G hE hEd hfd hfd0 Q hQ0 hQlocal
  have hsub : PParabolic.euclideanBall (n := n) R ⊆ D := by
    intro x hx
    change PParabolic.spatialLength x < 2*R
    change PParabolic.spatialLength x < R at hx
    linarith
  have hterm : (∫ x in PParabolic.euclideanBall R, Q (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) x) =
      ∫ x in PParabolic.euclideanBall R, U (x,T) := by
    apply integral_congr_ae
    filter_upwards [ae_mono Measure.restrict_le_self (hQ (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)),
      ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall R).measurableSet] with x hx hxR
    rw [hx, indicator_of_mem (hsub hxR)]
    rfl
  have hinit : (∫ x in D, Q (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x) = ∫ x in D, U (x,b) := by
    apply integral_congr_ae
    filter_upwards [ae_mono Measure.restrict_le_self (hQ (PParabolic.FunctionSpaces.Evolution.initialTime hbt)),
      ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall (2*R)).measurableSet] with x hx hxD
    rw [hx, indicator_of_mem hxD]
    rfl
  rw [hterm,hinit] at hmass
  exact ⟨η,hη,hηc,hηs,hη01,hηone,hηg,hmass⟩

/-- The source forced-flux estimate on a finite ball without a global L¹ path. -/
private theorem exists_local_forced_flux_without_global_trace
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val) :
    ∃ cf Cf : ℝ, 0 < cf ∧ 0 < Cf ∧
    ∀ (R b T : ℝ), 0 < R → b < T →
    ∀ (U f : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      (∀ a c : ℝ, a < c → PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p Set.univ a c U G) →
      PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p Set.univ b T U f G →
      MemLp f ⊤ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b T) →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b T, 0 ≤ f y) →
      Continuous U → (∃ K : ℝ, ∀ y, |U y| ≤ K) → (∀ y, 0 ≤ U y) →
    let S := essSup (fun t : PParabolic.FunctionSpaces.Evolution.Time b T =>
      ∫ x, U (x,t.val) ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (4*R))) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) +
      ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (4*R)) b T
    (T-b)*S^(p.val-2) ≤ cf*R^(PParabolic.Capacity.Internal.Necessity.growthLambda n p.val) →
    Integrable (fun y => ‖G y‖^(p.val-1)) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (2*R)) b T) ∧
    (∫ y, ‖G y‖^(p.val-1) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (2*R)) b T) ≤
      Cf*(T-b)^(1/PParabolic.Capacity.Internal.Necessity.growthLambda n p.val)*S^(1+(p.val-2)/PParabolic.Capacity.Internal.Necessity.growthLambda n p.val) := by
  obtain ⟨cf,Cf,hcf,hCf,HF⟩ := PParabolic.Boundary.Internal.Necessity.exists_original_forced_flux_bound n hn p hp2
  refine ⟨cf,Cf,hcf,hCf,?_⟩
  intro R b T hR hbt U f G hlocal he hf hf0 hcont hbound hU0
  dsimp only
  intro hsmall
  let D := PParabolic.euclideanBall (n := n) (4*R)
  have hDo : IsOpen D := PParabolic.Analysis.isOpen_euclideanBall (4*R)
  have hb : Bornology.IsBounded D := PParabolic.Analysis.isBounded_euclideanBall (4*R)
  have hcD : IsCompact (closure D) := hb.isCompact_closure
  have hp := PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2
  obtain ⟨P,hP,_hL1⟩ := PParabolic.Boundary.Internal.Evolution.continuous_source_local_l1_trace
    hDo.measurableSet hcD hbt U hcont.continuousOn
  have hEd : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T U G := by
    have hlarge := hlocal (b-1) (T+1) (by linarith)
    exact hlarge.localEnergy D hDo hcD (subset_univ _) b T (by linarith) hbt (by linarith)
  have hed : PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p D b T U f G := he.restrict (subset_univ _) le_rfl le_rfl
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T ≤ PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b T :=
    PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (subset_univ _) Subset.rfl
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo b T)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) :=
    inferInstanceAs (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure D).prod (volume.restrict (Ioo b T))))
  have hfd : MemLp f p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) :=
    (hf.mono_measure hμ).mono_exponent le_top
  have hPa : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (P.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => U (x,t.val) :=
    Filter.Eventually.of_forall (fun t => hP (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
  obtain ⟨z,d,hfull,heq,_hgrad⟩ :=
    PParabolic.Capacity.Internal.LocalEnergy.Weak.Trace.exists_forced_full_energy_witness_of_raw hn p hDo hb hp
      U f G hEd hfd hed P hPa
  have hfT : MemLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => f (y.1,y.2.val)) ⊤
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.memLp_on_spaceTime (hf.mono_measure hμ)
  have hf0T : ∀ᵐ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
      0 ≤ f (y.1,y.2.val) := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mpr (ae_mono hμ hf0)
  have hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (P.interior t : PParabolic.Space n → ℝ) :=
    Filter.Eventually.of_forall (fun t => (hP (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)).symm)
  have hcontw : ContinuousOn (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => U (y.1,y.2.val)) (D ×ˢ Set.univ) := by
    exact (hcont.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).continuousOn
  have hboundw : ∃ K : ℝ, ∀ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, y.1 ∈ D → |U (y.1,y.2.val)| ≤ K := by
    obtain ⟨K,hK⟩ := hbound
    exact ⟨K,fun y _ => hK _⟩
  have hU0w : ∀ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, y.1 ∈ D → 0 ≤ U (y.1,y.2.val) :=
    fun y _ => hU0 _
  have hsmall' : (T-b)*(essSup
      (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x, U (x,t.val) ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) +
      (∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, f (y.1,y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))^(p.val-2)
      ≤ cf*R^(PParabolic.Capacity.Internal.Necessity.growthLambda n p.val) := by
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure D b T f]
    exact hsmall
  obtain ⟨hgi,hflux⟩ := HF R hR b T hbt P U G
    (fun y => f (y.1,y.2.val)) hEd hcontw hboundw hshare hU0w hfT hf0T
    ⟨z,d,hfull,heq⟩ hsmall'
  rw [PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure D b T f] at hflux
  exact ⟨hgi,hflux⟩
end Wiener.Necessity


public section
noncomputable section
namespace Wiener.Necessity
open MeasureTheory Set Filter Wiener Evolution
open scoped ENNReal Topology

/-- The actual mass on each eligible ball is bounded by the localized running maximum. -/
private theorem localized_running_max_ball_mass {n : ℕ} {b T : ℝ}
    (hbt : b < T) (p ρ M : ℝ) (hp : 2 < p) (hρ : 0 < ρ) (hM : 0 ≤ M)
    (U : PParabolic.Space n × ℝ → ℝ) (hU : Continuous U)
    (hU0 : ∀ z, 0 ≤ U z) (hUM : ∀ z, U z ≤ M)
    (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (hst : s.val ≤ t.val) (R : ℝ) (hρR : ρ ≤ R) :
    let A := fun q : PParabolic.FunctionSpaces.Evolution.ClosedTime b T => Set.range (fun r : {r : ℝ // ρ ≤ r} =>
      r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) * ∫ x in PParabolic.euclideanBall r.val, U (x,q.val))
    let N := fun q => sSup (A q)
    let Mρ := sSup (N '' {q : PParabolic.FunctionSpaces.Evolution.ClosedTime b T | q.val ≤ t.val})
    (∫ x in PParabolic.euclideanBall R, U (x,s.val)) ≤ R ^ PParabolic.Capacity.Internal.Necessity.growthNu n p * Mρ := by
  let A := fun q : PParabolic.FunctionSpaces.Evolution.ClosedTime b T => Set.range (fun r : {r : ℝ // ρ ≤ r} =>
    r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) * ∫ x in PParabolic.euclideanBall r.val, U (x,q.val))
  let N := fun q => sSup (A q)
  let I : Set (PParabolic.FunctionSpaces.Evolution.ClosedTime b T) := {q | q.val ≤ t.val}
  let Mρ := sSup (N '' I)
  have hh := PParabolic.Boundary.Internal.Necessity.bounded_source_restricted_growth_and_running_max hbt p ρ M hp hρ hM U hU hU0 hUM
  have hA : ∀ q, BddAbove (A q) := hh.1
  have hN : Continuous N := hh.2.1
  have hIc : IsCompact I := isCompact_univ.of_isClosed_subset
    (isClosed_le continuous_subtype_val continuous_const) (subset_univ _)
  have hMb : BddAbove (N '' I) := (hIc.image hN).bddAbove
  have hNM : N s ≤ Mρ := le_csSup hMb ⟨s,hst,rfl⟩
  have hR : 0 < R := hρ.trans_le hρR
  have hnr : R ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) * ∫ x in PParabolic.euclideanBall R, U (x,s.val) ≤ N s :=
    le_csSup (hA s) ⟨⟨R,hρR⟩,rfl⟩
  have hcancel : R ^ PParabolic.Capacity.Internal.Necessity.growthNu n p * R ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) = 1 := by
    rw [← Real.rpow_add hR, add_neg_cancel, Real.rpow_zero]
  have hm := mul_le_mul_of_nonneg_left (hnr.trans hNM) (Real.rpow_nonneg hR.le (PParabolic.Capacity.Internal.Necessity.growthNu n p))
  rw [← mul_assoc,hcancel,one_mul] at hm
  exact hm
end Wiener.Necessity


public section
noncomputable section
namespace Wiener.Necessity
open MeasureTheory Set Filter Wiener Evolution
open scoped ENNReal Topology

/-- The local running maximum bounds the essential mass on the actual ball. -/
private theorem localized_running_max_essential_ball_mass {n : ℕ} {b T : ℝ}
    (hbt : b < T) (p ρ M : ℝ) (hp : 2 < p) (hρ : 0 < ρ) (hM : 0 ≤ M)
    (U : PParabolic.Space n × ℝ → ℝ) (hU : Continuous U)
    (hU0 : ∀ z, 0 ≤ U z) (hUM : ∀ z, U z ≤ M) (R : ℝ) (hρR : ρ ≤ R) :
    let A := fun q : PParabolic.FunctionSpaces.Evolution.ClosedTime b T => Set.range (fun r : {r : ℝ // ρ ≤ r} =>
      r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) * ∫ x in PParabolic.euclideanBall r.val, U (x,q.val))
    let N := fun q => sSup (A q)
    let Mρ := sSup (N '' {q : PParabolic.FunctionSpaces.Evolution.ClosedTime b T | q.val ≤ T})
    let mass := fun s : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x, U (x,s.val) ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)
    0 ≤ essSup mass (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      essSup mass (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ R ^ PParabolic.Capacity.Internal.Necessity.growthNu n p * Mρ := by
  let A := fun q : PParabolic.FunctionSpaces.Evolution.ClosedTime b T => Set.range (fun r : {r : ℝ // ρ ≤ r} =>
    r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) * ∫ x in PParabolic.euclideanBall r.val, U (x,q.val))
  let N := fun q => sSup (A q)
  let Mρ := sSup (N '' {q : PParabolic.FunctionSpaces.Evolution.ClosedTime b T | q.val ≤ T})
  let mass := fun s : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x, U (x,s.val) ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)
  have hm (s : PParabolic.FunctionSpaces.Evolution.Time b T) : 0 ≤ mass s ∧ mass s ≤ R ^ PParabolic.Capacity.Internal.Necessity.growthNu n p * Mρ := by
    have h0 : 0 ≤ mass s := integral_nonneg (fun x => hU0 (x,s.val))
    let sc : PParabolic.FunctionSpaces.Evolution.ClosedTime b T := PParabolic.FunctionSpaces.Evolution.Time.toClosed s
    have hmass := localized_running_max_ball_mass hbt p ρ M hp hρ hM U hU hU0 hUM
      sc (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) s.property.2.le R hρR
    exact ⟨h0,hmass⟩
  let : NeZero (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := ⟨by
    intro hz
    have hh : PParabolic.FunctionSpaces.Evolution.timeMeasure b T univ = 0 := by rw [hz]; rfl
    rw [PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_univ,Real.volume_Ioo] at hh
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hbt)).ne' hh⟩
  have hupper : ∀ᵐ s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, mass s ≤ R ^ PParabolic.Capacity.Internal.Necessity.growthNu n p * Mρ :=
    Filter.Eventually.of_forall (fun s => (hm s).2)
  have hlower : ∀ᵐ s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, 0 ≤ mass s :=
    Filter.Eventually.of_forall (fun s => (hm s).1)
  have hbd : IsBoundedUnder (· ≤ ·) (ae (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) mass := ⟨_,hupper⟩
  have hco : IsCoboundedUnder (· ≤ ·) (ae (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) mass := by
    refine ⟨0,?_⟩
    intro a ha
    have ha' : ∀ᵐ s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, mass s ≤ a := Filter.eventually_map.mp ha
    obtain ⟨s,hs0,hs⟩ := (hlower.and ha').exists
    exact hs0.trans hs
  have hess : essSup mass (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ R ^ PParabolic.Capacity.Internal.Necessity.growthNu n p * Mρ :=
    essSup_le_of_ae_le _ hupper hco
  have hess0 : 0 ≤ essSup mass (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    have hae := ae_le_essSup hbd
    obtain ⟨s,hs0,hs⟩ := (hlower.and hae).exists
    exact hs0.trans hs
  exact ⟨hess0,hess⟩
end Wiener.Necessity


public section
noncomputable section
namespace Wiener.Necessity
open MeasureTheory Set Filter Wiener Evolution LocalEnergy.Weak
open scoped ENNReal Topology

/-- Actual local solution mass plus forcing is controlled by the source growth budget. -/
private theorem localized_running_max_forcing_budget {n : ℕ} {b T : ℝ}
    (hbt : b < T) (p ρ M : ℝ) (hp : 2 < p) (hρ : 0 < ρ) (hM : 0 ≤ M)
    (U f : PParabolic.Space n × ℝ → ℝ) (hU : Continuous U)
    (hU0 : ∀ z, 0 ≤ U z) (hUM : ∀ z, U z ≤ M)
    (_hf : Integrable f (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b T))
    (hf0 : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b T, 0 ≤ f y)
    (hF : BddAbove (Set.range (fun r : {r : ℝ // 0 < r} =>
      r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) * ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r.val) b T)))
    (R : ℝ) (hρR : ρ ≤ R) :
    let A := fun q : PParabolic.FunctionSpaces.Evolution.ClosedTime b T => Set.range (fun r : {r : ℝ // ρ ≤ r} =>
      r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) * ∫ x in PParabolic.euclideanBall r.val, U (x,q.val))
    let N := fun q => sSup (A q)
    let Mρ := sSup (N '' {q : PParabolic.FunctionSpaces.Evolution.ClosedTime b T | q.val ≤ T})
    let F := sSup (Set.range (fun r : {r : ℝ // 0 < r} =>
      r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) * ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r.val) b T))
    let S := essSup (fun s : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x, U (x,s.val) ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R))
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) + ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b T
    0 ≤ Mρ ∧ 0 ≤ F ∧ 0 ≤ S ∧ S ≤ R ^ PParabolic.Capacity.Internal.Necessity.growthNu n p * (Mρ + F) := by
  let A := fun q : PParabolic.FunctionSpaces.Evolution.ClosedTime b T => Set.range (fun r : {r : ℝ // ρ ≤ r} =>
    r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) * ∫ x in PParabolic.euclideanBall r.val, U (x,q.val))
  let N := fun q => sSup (A q)
  let Mρ := sSup (N '' {q : PParabolic.FunctionSpaces.Evolution.ClosedTime b T | q.val ≤ T})
  let F := sSup (Set.range (fun r : {r : ℝ // 0 < r} =>
    r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) * ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r.val) b T))
  let E := essSup (fun s : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x, U (x,s.val) ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R))
    (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
  let J := ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b T
  have hR : 0 < R := hρ.trans_le hρR
  have hE := localized_running_max_essential_ball_mass hbt p ρ M hp hρ hM U hU hU0 hUM R hρR
  have hMρ : 0 ≤ Mρ := by
    have hr : 0 < R ^ PParabolic.Capacity.Internal.Necessity.growthNu n p := Real.rpow_pos_of_pos hR _
    have hh := hE.1.trans hE.2
    nlinarith
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) R) b T ≤ PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b T :=
    PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (subset_univ _) Subset.rfl
  have hJ : 0 ≤ J := integral_nonneg_of_ae (ae_mono hμ hf0)
  have hF0 : 0 ≤ F := by
    have hμ1 : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) 1) b T ≤ PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b T :=
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (subset_univ _) Subset.rfl
    have hh : 0 ≤ ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) 1) b T :=
      integral_nonneg_of_ae (ae_mono hμ1 hf0)
    have hb := le_csSup hF ⟨⟨1,by norm_num⟩,rfl⟩
    have hb' : (∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) 1) b T) ≤ F := by
      simpa only [F,Real.one_rpow,one_mul] using hb
    exact hh.trans hb'
  have hJF : J ≤ R ^ PParabolic.Capacity.Internal.Necessity.growthNu n p * F := by
    have hh : R ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) * J ≤ F :=
      le_csSup hF ⟨⟨R,hR⟩,rfl⟩
    have hc : R ^ PParabolic.Capacity.Internal.Necessity.growthNu n p * R ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) = 1 := by
      rw [← Real.rpow_add hR, add_neg_cancel, Real.rpow_zero]
    have hh' := mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hR.le (PParabolic.Capacity.Internal.Necessity.growthNu n p))
    rwa [← mul_assoc,hc,one_mul] at hh'
  have hS0 : 0 ≤ E+J := add_nonneg hE.1 hJ
  have hSbound : E+J ≤ R ^ PParabolic.Capacity.Internal.Necessity.growthNu n p * (Mρ+F) := by
    have hh := add_le_add hE.2 hJF
    nlinarith only [hh]
  exact ⟨hMρ,hF0,hS0,hSbound⟩
end Wiener.Necessity


public section
noncomputable section
namespace Wiener.Necessity
open MeasureTheory Set Filter Wiener Evolution LocalEnergy.Weak
open scoped ENNReal Topology

/-- Initial source mass and forcing are controlled by their actual norm suprema. -/
private theorem localized_initial_mass_and_forcing {n : ℕ} {b T : ℝ} (p : ℝ)
    (U f : PParabolic.Space n × ℝ → ℝ)
    (hN : BddAbove (Set.range (fun r : {r : ℝ // 0 < r} =>
      r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) * ∫ x in PParabolic.euclideanBall r.val, U (x,b))))
    (hF : BddAbove (Set.range (fun r : {r : ℝ // 0 < r} =>
      r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) * ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r.val) b T)))
    (R : ℝ) (hR : 0 < R) :
    let N := sSup (Set.range (fun r : {r : ℝ // 0 < r} =>
      r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) * ∫ x in PParabolic.euclideanBall r.val, U (x,b)))
    let F := sSup (Set.range (fun r : {r : ℝ // 0 < r} =>
      r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) * ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r.val) b T))
    (∫ x in PParabolic.euclideanBall R, U (x,b)) + (∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b T) ≤
      R ^ PParabolic.Capacity.Internal.Necessity.growthNu n p * (N+F) := by
  let N := sSup (Set.range (fun r : {r : ℝ // 0 < r} =>
    r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) * ∫ x in PParabolic.euclideanBall r.val, U (x,b)))
  let F := sSup (Set.range (fun r : {r : ℝ // 0 < r} =>
    r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) * ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r.val) b T))
  have hn : R ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) * (∫ x in PParabolic.euclideanBall R, U (x,b)) ≤ N :=
    le_csSup hN ⟨⟨R,hR⟩,rfl⟩
  have hf : R ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) * (∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b T) ≤ F :=
    le_csSup hF ⟨⟨R,hR⟩,rfl⟩
  have hc : R ^ PParabolic.Capacity.Internal.Necessity.growthNu n p * R ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) = 1 := by
    rw [← Real.rpow_add hR, add_neg_cancel, Real.rpow_zero]
  have hh := mul_le_mul_of_nonneg_left (add_le_add hn hf) (Real.rpow_nonneg hR.le (PParabolic.Capacity.Internal.Necessity.growthNu n p))
  have hid : R ^ PParabolic.Capacity.Internal.Necessity.growthNu n p *
      (R ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) * (∫ x in PParabolic.euclideanBall R, U (x,b)) +
       R ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) * (∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b T)) =
      (∫ x in PParabolic.euclideanBall R, U (x,b)) + (∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b T) := by
    calc
      _ = (R ^ PParabolic.Capacity.Internal.Necessity.growthNu n p * R ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p)) *
        ((∫ x in PParabolic.euclideanBall R, U (x,b)) + (∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b T)) := by ring
      _ = _ := by rw [hc,one_mul]
  rw [hid] at hh
  exact hh
end Wiener.Necessity


public section
noncomputable section
namespace Wiener.Necessity
open MeasureTheory Set Filter Wiener Evolution LocalEnergy.Weak
open scoped ENNReal Topology

/-- A localized normalized endpoint bound with constants independent of the radius. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.exists_localized_normalized_endpoint_bound (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ c C₁ C₂ : ℝ, 0 < c ∧ 0 < C₁ ∧ 0 < C₂ ∧
    ∀ (b T ρ M : ℝ), b < T → 0 < ρ → 0 ≤ M →
    ∀ (U f : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      (∀ a d : ℝ, a < d → PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p Set.univ a d U G) →
      PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p Set.univ b T U f G →
      MemLp f ⊤ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b T) →
      (∃ K : Set (PParabolic.Space n × ℝ), IsCompact K ∧
        ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b T, y ∉ K → f y = 0) →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b T, 0 ≤ f y) →
      Continuous U → (∀ z, 0 ≤ U z) → (∀ z, U z ≤ M) →
      BddAbove (Set.range (fun r : {r : ℝ // 0 < r} =>
        r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * ∫ x in PParabolic.euclideanBall r.val, U (x,b))) →
      BddAbove (Set.range (fun r : {r : ℝ // 0 < r} =>
        r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r.val) b T)) →
    let N₀ := sSup (Set.range (fun r : {r : ℝ // 0 < r} =>
      r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * ∫ x in PParabolic.euclideanBall r.val, U (x,b)))
    let F := sSup (Set.range (fun r : {r : ℝ // 0 < r} =>
      r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r.val) b T))
    let A := fun q : PParabolic.FunctionSpaces.Evolution.ClosedTime b T => Set.range (fun r : {r : ℝ // ρ ≤ r} =>
      r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * ∫ x in PParabolic.euclideanBall r.val, U (x,q.val))
    let N := fun q => sSup (A q)
    let Mρ := sSup (N '' {q : PParabolic.FunctionSpaces.Evolution.ClosedTime b T | q.val ≤ T})
    (T-b)*(Mρ+F)^(p.val-2) ≤ c →
    ∀ R : ℝ, ρ ≤ R →
      R ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * ∫ x in PParabolic.euclideanBall R, U (x,T) ≤
        C₁*(N₀+F) + C₂*(T-b)^(1/PParabolic.Capacity.Internal.Necessity.growthLambda n p.val) *
          (Mρ+F)^(1+1/PParabolic.Capacity.Internal.Necessity.growthNu n p.val) := by
  obtain ⟨C₀,hC₀,HC⟩ := Wiener.Necessity.exists_local_cutoff_mass_without_global_trace
  obtain ⟨cf,Cf,hcf,hCf,HF⟩ := Wiener.Necessity.exists_local_forced_flux_without_global_trace n hn p hp
  let ν := PParabolic.Capacity.Internal.Necessity.growthNu n p.val
  let L := PParabolic.Capacity.Internal.Necessity.growthLambda n p.val
  let A₄ := (4:ℝ)^ν
  let α := 1+1/ν
  let c := cf/A₄^(p.val-2)
  let C₁ := (2:ℝ)^ν
  let C₂ := C₀*Cf*A₄^α
  have hA₄ : 0 < A₄ := Real.rpow_pos_of_pos (by norm_num) _
  have hc : 0 < c := div_pos hcf (Real.rpow_pos_of_pos hA₄ _)
  have hC₁ : 0 < C₁ := Real.rpow_pos_of_pos (by norm_num) _
  have hC₂ : 0 < C₂ := mul_pos (mul_pos hC₀ hCf) (Real.rpow_pos_of_pos hA₄ _)
  refine ⟨c,C₁,C₂,hc,hC₁,hC₂,?_⟩
  intro b T ρ M hbt hρ hM U f G hlocal he hf hfc hf0 hcont hU0 hUM hN hF
  dsimp only
  let N₀ := sSup (Set.range (fun r : {r : ℝ // 0 < r} =>
    r.val ^ (-ν) * ∫ x in PParabolic.euclideanBall r.val, U (x,b)))
  let F := sSup (Set.range (fun r : {r : ℝ // 0 < r} =>
    r.val ^ (-ν) * ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r.val) b T))
  let A := fun q : PParabolic.FunctionSpaces.Evolution.ClosedTime b T => Set.range (fun r : {r : ℝ // ρ ≤ r} =>
    r.val ^ (-ν) * ∫ x in PParabolic.euclideanBall r.val, U (x,q.val))
  let N := fun q => sSup (A q)
  let Mρ := sSup (N '' {q : PParabolic.FunctionSpaces.Evolution.ClosedTime b T | q.val ≤ T})
  intro hsmall R hρR
  have hR : 0 < R := hρ.trans_le hρR
  have h2R : 0 < 2*R := by positivity
  have h4R : 0 < 4*R := by positivity
  have hρ4R : ρ ≤ 4*R := by linarith
  have hfint := PParabolic.Boundary.Internal.Necessity.bounded_compact_forcing_integrable f hf hfc
  have hbudget := Wiener.Necessity.localized_running_max_forcing_budget hbt p.val ρ M hp hρ hM U f hcont hU0 hUM
    hfint hf0 hF (4*R) hρ4R
  let S := essSup (fun s : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x, U (x,s.val) ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (4*R)))
    (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) + ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (4*R)) b T
  have hS : 0 ≤ S := hbudget.2.2.1
  have hH : 0 ≤ Mρ+F := add_nonneg hbudget.1 hbudget.2.1
  have hSbound : S ≤ A₄*R^ν*(Mρ+F) := by
    have hh := hbudget.2.2.2
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hR.le] at hh
    exact hh
  have hscale := PParabolic.Boundary.Internal.Necessity.growth_flux_scaling_algebra n p.val R S (Mρ+F) (T-b) (T-b)
    cf C₀ Cf hp hR hS hH (sub_nonneg.mpr hbt.le) le_rfl hC₀.le hCf.le hSbound hsmall
  obtain ⟨_hi,hflux⟩ := HF R b T hR hbt U f G hlocal he hf hf0 hcont
    ⟨M,fun z => by simpa only [abs_of_nonneg (hU0 z)] using hUM z⟩ hU0 hscale.1
  obtain ⟨η,hη,hηc,hηs,hη01,hηone,hηg,hmass⟩ := HC n p R b T hR hbt U f G
    hlocal he hf hf0 hcont hU0
  have hfirst := Wiener.Necessity.localized_initial_mass_and_forcing p.val U f hN hF (2*R) h2R
  have hfirst' : (∫ x in PParabolic.euclideanBall (n := n) (2*R), U (x,b)) +
      (∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (2*R)) b T) ≤
        C₁*R^ν*(N₀+F) := by
    have hh := hfirst
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hR.le] at hh
    exact hh
  have hmass' : (∫ x in PParabolic.euclideanBall R, U (x,T)) ≤ C₁*R^ν*(N₀+F) +
      C₀/R * ∫ y, ‖G y‖^(p.val-1) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (2*R)) b T := by
    linarith only [hmass,hfirst']
  have hRpow : 0 ≤ R^(-ν) := Real.rpow_nonneg hR.le _
  have hfactor : 0 ≤ R^(-ν)*(C₀/R) := mul_nonneg hRpow (div_nonneg hC₀.le hR.le)
  have hscaled := mul_le_mul_of_nonneg_left hmass' hRpow
  rw [mul_add] at hscaled
  have hfluxscaled := mul_le_mul_of_nonneg_left hflux hfactor
  have hcancel : R^(-ν)*R^ν = 1 := by rw [← Real.rpow_add hR, neg_add_cancel, Real.rpow_zero]
  have hfirstNorm : R^(-ν)*(C₁*R^ν*(N₀+F)) = C₁*(N₀+F) := by
    calc
      _ = C₁*(R^(-ν)*R^ν)*(N₀+F) := by ring
      _ = _ := by rw [hcancel,mul_one]
  rw [hfirstNorm] at hscaled
  have hfluxNorm : R^(-ν)*(C₀/R)*(Cf*(T-b)^(1/L)*S^(1+(p.val-2)/L)) ≤
      C₂*(T-b)^(1/L)*(Mρ+F)^α := hscale.2
  nlinarith only [hscaled,hfluxscaled,hfluxNorm]
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open MeasureTheory Set Filter Wiener Evolution
open scoped ENNReal Topology

private theorem normalized_smallness_strict
    {T B C₁ C₂ K c₀ L ν a : ℝ}
    (hT : 0 < T) (hB : 0 < B) (hC₂ : 0 < C₂) (hL : 0 < L)
    (hν : 0 < ν)
    (hK : C₁ < K) (hK1 : 0 < K+1) (hc₀ : 0 < c₀)
    (hc₀le : c₀ ≤ ((K-C₁)/(2*C₂*(K+1)^(1+1/ν)))^L)
    (hsmall : T*B^a ≤ c₀) :
    C₁ + C₂*(T*B^a)^(1/L)*(K+1)^(1+1/ν) < K := by
  have hbase : 0 < (K-C₁)/(2*C₂*(K+1)^(1+1/ν)) := by positivity
  have hbaseEq :
      (((K-C₁)/(2*C₂*(K+1)^(1+1/ν)))^L)^(1/L) =
        (K-C₁)/(2*C₂*(K+1)^(1+1/ν)) := by
    rw [← Real.rpow_mul hbase.le]
    have hpow : L*(1/L) = 1 := by field_simp
    rw [hpow, Real.rpow_one]
  have hδ0 : (T*B^a)^(1/L) ≤ c₀^(1/L) :=
    Real.rpow_le_rpow (by positivity) hsmall (one_div_nonneg.mpr hL.le)
  have hδ1 : c₀^(1/L) ≤
      (((K-C₁)/(2*C₂*(K+1)^(1+1/ν)))^L)^(1/L) :=
    Real.rpow_le_rpow hc₀.le hc₀le (one_div_nonneg.mpr hL.le)
  rw [hbaseEq] at hδ1
  have hδ := hδ0.trans hδ1
  have hterm : C₂*(T*B^a)^(1/L)*(K+1)^(1+1/ν) ≤ (K-C₁)/2 := by
    calc
      _ ≤ C₂*((K-C₁)/(2*C₂*(K+1)^(1+1/ν)))*(K+1)^(1+1/ν) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ hC₂.le)
          (Real.rpow_nonneg hK1.le _)
      _ = (K-C₁)/2 := by field_simp
  linarith

private theorem normalized_to_mass_form
    {T B C₁ C₂ K L ν a : ℝ}
    (hT : 0 < T) (hB : 0 < B) (hL : 0 < L)
    (hν : 0 < ν) (hrel : ν*a = L)
    (hK1 : 0 < K+1)
    (hnorm : C₁ + C₂*(T*B^a)^(1/L)*(K+1)^(1+1/ν) < K) :
    C₁*B + C₂*T^(1/L)*((K+1)*B)^(1+1/ν) < K*B := by
  have hratio : a/L = 1/ν := by
    have hh := hrel
    field_simp at hh ⊢
    nlinarith
  have hBpow : (B^a)^(1/L) = B^(1/ν) := by
    rw [← Real.rpow_mul hB.le]
    rw [show a*(1/L) = 1/ν by
      have hh := hratio
      field_simp at hh ⊢
      nlinarith]
  have hBalpha : B^(1+1/ν) = B * B^(1/ν) := by
    rw [Real.rpow_add hB, Real.rpow_one]
  have hKpow : ((K+1)*B)^(1+1/ν) =
      (K+1)^(1+1/ν)*B^(1+1/ν) :=
    Real.mul_rpow hK1.le hB.le
  have hTpow : (T*B^a)^(1/L) =
      T^(1/L)*(B^a)^(1/L) :=
    Real.mul_rpow hT.le (Real.rpow_nonneg hB.le _)
  have hid :
      T^(1/L)*((K+1)*B)^(1+1/ν) =
        (T*B^a)^(1/L)*(K+1)^(1+1/ν)*B := by
    rw [hKpow, hBalpha, hTpow, hBpow]
    ring
  have hterm : C₂*(T*B^a)^(1/L)*(K+1)^(1+1/ν) < K-C₁ := by
    linarith
  have hmul := mul_lt_mul_of_pos_right hterm hB
  calc
    C₁*B + C₂*T^(1/L)*((K+1)*B)^(1+1/ν) =
        C₁*B + C₂*(T^(1/L)*((K+1)*B)^(1+1/ν)) := by ring
    _ = C₁*B + C₂*((T*B^a)^(1/L)*(K+1)^(1+1/ν)*B) := by rw [hid]
    _ = B*(C₁+C₂*(T*B^a)^(1/L)*(K+1)^(1+1/ν)) := by ring
    _ < B*K := by nlinarith
    _ = K*B := by ring

/-- The zero-budget and first-hit bootstrap on one finite window. The budget
`N₀+F` in the local estimate is controlled by the original full budget
`N₀+FI`; the running function is the caller's actual continuous supremum. -/
private theorem first_hit_window_bootstrap
    (c C₁ C₂ L ν a : ℝ) (hc : 0 < c) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hL : 0 < L) (hν : 0 < ν) (ha : 0 < a) (hrel : ν*a = L) :
    ∃ K c₀ : ℝ, 4*C₁+2 < K ∧ 0 < c₀ ∧
    ∀ (b τ Td N₀ F FI : ℝ) (hτ : 0 < τ) (_hτTd : τ ≤ Td)
      (_hN₀ : 0 ≤ N₀) (_hF : 0 ≤ F) (_hFFI : F ≤ FI)
      (M : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+τ), ℝ)),
      M (PParabolic.FunctionSpaces.Evolution.initialTime (by linarith : b < b+τ)) ≤ N₀ →
      (∀ s, 0 ≤ M s) →
      (∀ s v, s.val ≤ v.val → M s ≤ M v) →
      (∀ s, τ*(M s+F)^a ≤ c →
        M s ≤ C₁*(N₀+F)+C₂*τ^(1/L)*(M s+F)^(1+1/ν)) →
    let B := N₀+FI
    (B = 0 → N₀ = 0 ∧ F = 0 ∧ FI = 0 ∧ ∀ s, M s = 0) ∧
    (0 < B → Td*B^a ≤ c₀ →
      FI ≤ B ∧
      C₁+C₂*(Td*B^a)^(1/L)*(K+1)^(1+1/ν) < K ∧
      (∀ s, M s < K*B) ∧
      (∀ s, M s ≤ K*B → Td*(M s+FI)^a ≤ c) ∧
      (∀ s, M s = K*B →
        M s ≤ C₁*B+C₂*Td^(1/L)*(M s+FI)^(1+1/ν)) ∧
      (∀ s, M s = K*B → False)) := by
  let K := 4*C₁+3
  let ccut := c/(2*(K+1)^a)
  let csmall := ((K-C₁)/(2*C₂*(K+1)^(1+1/ν)))^L
  let c₀ := min ccut csmall
  have hK : 4*C₁+2 < K := by dsimp [K]; linarith
  have hKgt : 1 < K := by dsimp [K]; linarith
  have hKC₁ : C₁ < K := by dsimp [K]; linarith
  have hK1 : 0 < K+1 := by linarith
  have hcutpos : 0 < ccut := by dsimp [ccut]; positivity
  have hsmallpos : 0 < csmall := by
    dsimp [csmall]
    have : 0 < (K-C₁)/(2*C₂*(K+1)^(1+1/ν)) := by positivity
    exact Real.rpow_pos_of_pos this _
  have hc₀ : 0 < c₀ := by dsimp [c₀]; exact lt_min hcutpos hsmallpos
  have hc₀cut : c₀ ≤ ccut := by dsimp [c₀]; exact min_le_left _ _
  have hc₀small : c₀ ≤ csmall := by dsimp [c₀]; exact min_le_right _ _
  refine ⟨K,c₀,hK,hc₀,?_⟩
  intro b τ Td N₀ F FI hτ hτTd hN₀ hF hFFI M hMinit hM0 hMmono hboot
  dsimp only
  let B := N₀+FI
  have hFI : 0 ≤ FI := hF.trans hFFI
  have hB0 : 0 ≤ B := add_nonneg hN₀ hFI
  have hFIle : FI ≤ B := by dsimp [B]; linarith
  have hTd : 0 < Td := hτ.trans_le hτTd
  constructor
  · intro hBzero
    have hNzero : N₀ = 0 := by linarith
    have hFIzero : FI = 0 := by linarith
    have hFzero : F = 0 := by linarith
    have hMinitial : M (PParabolic.FunctionSpaces.Evolution.initialTime (by linarith : b < b+τ)) = 0 :=
      le_antisymm (by simpa [hNzero] using hMinit) (hM0 _)
    have hboot0 : ∀ s, τ*(M s)^a ≤ c → M s ≤ C₂*τ^(1/L)*(M s)^(1+1/ν) := by
      intro s hs
      have hh := hboot s (by simpa [hFzero] using hs)
      simpa [hNzero,hFzero] using hh
    exact ⟨hNzero,hFzero,hFIzero,
      zero_of_local_bootstrap hτ hc hC₂ hν ha M hMinitial hM0 hMmono hboot0⟩
  · intro hBpos hsmall
    have hnorm := normalized_smallness_strict hTd hBpos hC₂ hL hν hKC₁ hK1 hc₀
      hc₀small hsmall
    have hmass := normalized_to_mass_form hTd hBpos hL hν hrel hK1 hnorm
    have hsmallOnBound (s : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+τ)) (hMs : M s ≤ K*B) :
        Td*(M s+FI)^a ≤ c := by
      have hupper : M s+FI ≤ (K+1)*B := by linarith
      have hbase : 0 ≤ M s+FI := add_nonneg (hM0 s) hFI
      have hpow := Real.rpow_le_rpow hbase hupper ha.le
      have hfac : 0 ≤ (K+1)^a := Real.rpow_nonneg hK1.le _
      have hmul : (K+1)^a*(Td*B^a) ≤ (K+1)^a*c₀ :=
        mul_le_mul_of_nonneg_left hsmall hfac
      have hpowprod : ((K+1)*B)^a = (K+1)^a*B^a := Real.mul_rpow hK1.le hBpos.le
      calc
        Td*(M s+FI)^a ≤ Td*((K+1)*B)^a := mul_le_mul_of_nonneg_left hpow hTd.le
        _ = (K+1)^a*(Td*B^a) := by rw [hpowprod]; ring
        _ ≤ (K+1)^a*c₀ := hmul
        _ ≤ c/2 := by
          have hpowpos : 0 < (K+1)^a := Real.rpow_pos_of_pos hK1 _
          have hh := mul_le_mul_of_nonneg_left hc₀cut hpowpos.le
          dsimp [ccut] at hh
          calc
            (K+1)^a*c₀ ≤ (K+1)^a*(c/(2*(K+1)^a)) := hh
            _ = c/2 := by field_simp
        _ ≤ c := by linarith
    have hbootAtBound (s : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+τ)) (hMs : M s ≤ K*B) :
        M s ≤ C₁*B+C₂*Td^(1/L)*(M s+FI)^(1+1/ν) := by
      have hbase : 0 ≤ M s+F := add_nonneg (hM0 s) hF
      have hbaseFI : 0 ≤ M s+FI := add_nonneg (hM0 s) hFI
      have hpow : (M s+F)^a ≤ (M s+FI)^a :=
        Real.rpow_le_rpow hbase (by linarith only [hFFI]) ha.le
      have hs : τ*(M s+F)^a ≤ c := by
        have hh := mul_le_mul hτTd hpow (Real.rpow_nonneg hbase _) hTd.le
        exact hh.trans (hsmallOnBound s hMs)
      have hraw := hboot s hs
      have hfirst : C₁*(N₀+F) ≤ C₁*B := by
        apply mul_le_mul_of_nonneg_left _ hC₁.le
        dsimp [B]
        linarith
      have htimepow : τ^(1/L) ≤ Td^(1/L) :=
        Real.rpow_le_rpow hτ.le hτTd (one_div_nonneg.mpr hL.le)
      have hmasspow : (M s+F)^(1+1/ν) ≤ (M s+FI)^(1+1/ν) :=
        Real.rpow_le_rpow hbase (by linarith only [hFFI]) (by positivity)
      have hmult := mul_le_mul htimepow hmasspow (Real.rpow_nonneg hbase _) 
        (Real.rpow_nonneg hTd.le _)
      have hsecond : C₂*τ^(1/L)*(M s+F)^(1+1/ν) ≤
          C₂*Td^(1/L)*(M s+FI)^(1+1/ν) := by
        have hh := mul_le_mul_of_nonneg_left hmult hC₂.le
        nlinarith only [hh]
      exact hraw.trans (add_le_add hfirst hsecond)
    have hMlt (s : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+τ)) : M s < K*B := by
      by_contra hnlt
      have hge : K*B ≤ M s := le_of_not_gt hnlt
      have hstart : M (PParabolic.FunctionSpaces.Evolution.initialTime (by linarith : b < b+τ)) ≤ K*B := by
        have hh : B ≤ K*B := by nlinarith
        exact (hMinit.trans (by dsimp [B]; linarith)).trans hh
      have hend : K*B ≤ M (PParabolic.FunctionSpaces.Evolution.terminalTime (by linarith : b < b+τ)) :=
        hge.trans (hMmono s (PParabolic.FunctionSpaces.Evolution.terminalTime (by linarith : b < b+τ)) s.property.2)
      obtain ⟨v,hv⟩ := continuous_Icc_hit hτ M hstart hend
      have hraw := hbootAtBound v (by rw [hv])
      have hbase : 0 ≤ M v+FI := add_nonneg (hM0 v) hFI
      have hupper : M v+FI ≤ (K+1)*B := by rw [hv]; linarith
      have hpower := Real.rpow_le_rpow hbase hupper (show 0 ≤ 1+1/ν by positivity)
      have hcoef : 0 ≤ C₂*Td^(1/L) := mul_nonneg hC₂.le (Real.rpow_nonneg hTd.le _)
      have hh := mul_le_mul_of_nonneg_left hpower hcoef
      have hcontr : K*B ≤ C₁*B+C₂*Td^(1/L)*((K+1)*B)^(1+1/ν) := by
        nlinarith only [hv,hraw,hh]
      linarith only [hcontr,hmass]
    refine ⟨hFIle,hnorm,hMlt,hsmallOnBound,?_,?_⟩
    · intro s hs
      exact hbootAtBound s (by rw [hs])
    · intro s hs
      exact (ne_of_lt (hMlt s)) hs
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open MeasureTheory Set Filter Wiener Evolution LocalEnergy.Weak
open scoped ENNReal Topology

/-- A nonnegative forcing has a smaller growth budget on every interior window. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.localized_forcing_norm_restrict {n : ℕ} {b s T : ℝ}
    (_hbs : b < s) (hsT : s ≤ T) (p : ℝ) (f : PParabolic.Space n × ℝ → ℝ)
    (hf : Integrable f (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b T))
    (hf0 : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b T, 0 ≤ f y)
    (hF : BddAbove (Set.range (fun r : {r : ℝ // 0 < r} =>
      r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) * ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r.val) b T))) :
    let Fshort := Set.range (fun r : {r : ℝ // 0 < r} =>
      r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) * ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r.val) b s)
    let Ffull := Set.range (fun r : {r : ℝ // 0 < r} =>
      r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) * ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r.val) b T)
    BddAbove Fshort ∧ sSup Fshort ≤ sSup Ffull := by
  let Ffull := Set.range (fun r : {r : ℝ // 0 < r} =>
    r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) * ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r.val) b T)
  let FI := sSup Ffull
  have hterm (r : {r : ℝ // 0 < r}) :
      r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) * ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r.val) b s ≤ FI := by
    have hspace : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) r.val) b T ≤ PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b T :=
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (subset_univ _) Subset.rfl
    have htime : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) r.val) b s ≤
        PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r.val) b T :=
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono Subset.rfl (Ioo_subset_Ioo_right hsT)
    have hi := integral_mono_measure htime (ae_mono hspace hf0) (hf.mono_measure hspace)
    exact (mul_le_mul_of_nonneg_left hi (Real.rpow_nonneg r.property.le _)).trans
      (le_csSup hF ⟨r,rfl⟩)
  refine ⟨⟨FI,?_⟩,?_⟩
  · rintro _ ⟨r,rfl⟩
    exact hterm r
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨r,rfl⟩
    exact hterm r
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set Wiener Evolution

/-- A running supremum on an interior window is the same source time set. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.localized_running_max_window_eq {b c T : ℝ} (_hbc : b ≤ c) (hcT : c ≤ T)
    (N : ℝ → ℝ) :
    sSup ((fun q : PParabolic.FunctionSpaces.Evolution.ClosedTime b c => N q.val) '' Set.univ) =
      sSup ((fun q : PParabolic.FunctionSpaces.Evolution.ClosedTime b T => N q.val) '' {q | q.val ≤ c}) := by
  have hs : (fun q : PParabolic.FunctionSpaces.Evolution.ClosedTime b c => N q.val) '' Set.univ =
      (fun q : PParabolic.FunctionSpaces.Evolution.ClosedTime b T => N q.val) '' {q | q.val ≤ c} := by
    ext z
    constructor
    · rintro ⟨q,_hq,rfl⟩
      exact ⟨⟨q.val,q.property.1,q.property.2.trans hcT⟩,q.property.2,rfl⟩
    · rintro ⟨q,hq,rfl⟩
      exact ⟨⟨q.val,q.property.1,hq⟩,Set.mem_univ _,rfl⟩
  rw [hs]
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open MeasureTheory Set Filter Wiener Evolution
open scoped ENNReal Topology

/-- Initial value, nonnegativity and monotonicity for the actual running norm. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.localized_running_norm_initial_and_monotone {n : ℕ} {b T : ℝ}
    (hbt : b < T) (p ρ M : ℝ) (hp : 2 < p) (hρ : 0 < ρ) (hM : 0 ≤ M)
    (U : PParabolic.Space n × ℝ → ℝ) (hU : Continuous U)
    (hU0 : ∀ z, 0 ≤ U z) (hUM : ∀ z, U z ≤ M)
    (hN0 : BddAbove (Set.range (fun r : {r : ℝ // 0 < r} =>
      r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) * ∫ x in PParabolic.euclideanBall r.val, U (x,b)))) :
    let A := fun q : PParabolic.FunctionSpaces.Evolution.ClosedTime b T => Set.range (fun r : {r : ℝ // ρ ≤ r} =>
      r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) * ∫ x in PParabolic.euclideanBall r.val, U (x,q.val))
    let N := fun q => sSup (A q)
    let Mr := fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T => sSup (N '' {q : PParabolic.FunctionSpaces.Evolution.ClosedTime b T | q.val ≤ t.val})
    let N₀ := sSup (Set.range (fun r : {r : ℝ // 0 < r} =>
      r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) * ∫ x in PParabolic.euclideanBall r.val, U (x,b)))
    Mr (PParabolic.FunctionSpaces.Evolution.initialTime hbt) ≤ N₀ ∧ (∀ t, 0 ≤ Mr t) ∧
      (∀ s t, s.val ≤ t.val → Mr s ≤ Mr t) := by
  let A := fun q : PParabolic.FunctionSpaces.Evolution.ClosedTime b T => Set.range (fun r : {r : ℝ // ρ ≤ r} =>
    r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) * ∫ x in PParabolic.euclideanBall r.val, U (x,q.val))
  let N := fun q => sSup (A q)
  let I := fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T => {q : PParabolic.FunctionSpaces.Evolution.ClosedTime b T | q.val ≤ t.val}
  let Mr := fun t => sSup (N '' I t)
  let N₀ := sSup (Set.range (fun r : {r : ℝ // 0 < r} =>
    r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) * ∫ x in PParabolic.euclideanBall r.val, U (x,b)))
  have htrace := PParabolic.Boundary.Internal.Necessity.bounded_source_restricted_growth_and_running_max hbt p ρ M hp hρ hM U hU hU0 hUM
  have hA : ∀ q, BddAbove (A q) := htrace.1
  have hcont : Continuous N := htrace.2.1
  have hbdd (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) : BddAbove (N '' I t) := by
    have hc : IsCompact (I t) := isCompact_univ.of_isClosed_subset
      (isClosed_le continuous_subtype_val continuous_const) (subset_univ _)
    exact (hc.image hcont).bddAbove
  have hNpos (q : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) : 0 ≤ N q := by
    have hh := (PParabolic.Boundary.Internal.Necessity.bounded_source_normalized_mass_tail p M hp hM U hU hU0 hUM q.val ρ hρ).1
    exact hh.trans (le_csSup (hA q) ⟨⟨ρ,le_rfl⟩,rfl⟩)
  have hNinit : N (PParabolic.FunctionSpaces.Evolution.initialTime hbt) ≤ N₀ := by
    let : Nonempty {r : ℝ // ρ ≤ r} := ⟨⟨ρ, le_rfl⟩⟩
    apply csSup_le (Set.range_nonempty (fun r : {r : ℝ // ρ ≤ r} =>
      r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) * ∫ x in PParabolic.euclideanBall r.val, U (x,b)))
    rintro _ ⟨r,rfl⟩
    exact le_csSup hN0 ⟨⟨r.val,hρ.trans_le r.property⟩,rfl⟩
  change Mr (PParabolic.FunctionSpaces.Evolution.initialTime hbt) ≤ N₀ ∧ (∀ t, 0 ≤ Mr t) ∧
    (∀ s t, s.val ≤ t.val → Mr s ≤ Mr t)
  refine ⟨?_,?_,?_⟩
  · apply csSup_le (show (N '' I (PParabolic.FunctionSpaces.Evolution.initialTime hbt)).Nonempty from
      ⟨N (PParabolic.FunctionSpaces.Evolution.initialTime hbt),PParabolic.FunctionSpaces.Evolution.initialTime hbt,by change b ≤ b; exact le_rfl,rfl⟩)
    rintro _ ⟨q,hq,rfl⟩
    have heq : q = PParabolic.FunctionSpaces.Evolution.initialTime hbt := by
      apply Subtype.ext
      change q.val ≤ b at hq
      exact le_antisymm hq q.property.1
    simpa only [heq] using hNinit
  · intro t
    exact (hNpos t).trans (le_csSup (hbdd t) ⟨t,show t ∈ I t from by change t.val ≤ t.val; exact le_rfl,rfl⟩)
  · intro s t hst
    apply csSup_le (show (N '' I s).Nonempty from
      ⟨N (PParabolic.FunctionSpaces.Evolution.initialTime hbt),PParabolic.FunctionSpaces.Evolution.initialTime hbt,by change b ≤ s.val; exact s.property.1,rfl⟩)
    rintro _ ⟨q,hq,rfl⟩
    exact le_csSup (hbdd t) ⟨q,hq.trans hst,rfl⟩
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open MeasureTheory Set Filter Wiener Evolution LocalEnergy.Weak
open scoped ENNReal Topology

/-- The original source forcing supremum is nonnegative. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.localized_forcing_norm_nonnegative {n : ℕ} {b T : ℝ}
    (p : ℝ) (f : PParabolic.Space n × ℝ → ℝ)
    (hf0 : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b T, 0 ≤ f y)
    (hF : BddAbove (Set.range (fun r : {r : ℝ // 0 < r} =>
      r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) * ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r.val) b T))) :
    0 ≤ sSup (Set.range (fun r : {r : ℝ // 0 < r} =>
      r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) * ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r.val) b T)) := by
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) 1) b T ≤ PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b T :=
    PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (subset_univ _) Subset.rfl
  have hmass : 0 ≤ ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) 1) b T :=
    integral_nonneg_of_ae (ae_mono hμ hf0)
  have hh := le_csSup hF ⟨⟨1,by norm_num⟩,rfl⟩
  have hh' : (∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) 1) b T) ≤
      sSup (Set.range (fun r : {r : ℝ // 0 < r} =>
        r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) * ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r.val) b T)) := by
    simpa only [Real.one_rpow,one_mul] using hh
  exact hmass.trans hh'
end Wiener.Necessity
