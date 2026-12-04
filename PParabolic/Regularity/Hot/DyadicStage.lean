/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.RawOpen
public import PParabolic.Analysis.Standard.Measure
public import PParabolic.Regularity.Hot.OneStep
public import PParabolic.Equation.Evolution.Equation
import PParabolic.Analysis.PositivePartEnergy
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import PParabolic.Analysis.Geometry.EuclideanBall
import PParabolic.Regularity.Singular.Mass.Geometry
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Hot
end Wiener.LocalEnergy.Hot

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal BigOperators
namespace Wiener.LocalEnergy.Hot

private theorem bounded_energy_trace_closed_slice_order {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) {s T a b R k : ℝ} (hsa : s < a) (hab : a < b) (hbT : b < T)
    (hR : 0 < R) (hR8 : R < 8)
    (D : Set (PParabolic.Space n)) (hDR : D ⊆ {x : PParabolic.Space n | PParabolic.spatialLength x < R})
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p s T u G)
    (horder : ∀ᵐ z ∂volume.restrict
      (D ×ˢ Ioo a b), k ≤ u z) :
    ∀ t ∈ Icc a b, ∀ᵐ x ∂volume.restrict D, k ≤ u (x,t) := by
  let μ : Measure (PParabolic.Space n) := volume.restrict D
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    ((PParabolic.Analysis.isBounded_euclideanBall (n := n) R).subset hDR).measure_lt_top.ne
  have hsub : Icc a b ⊆ Ico s T := by
    intro t ht
    exact ⟨hsa.le.trans ht.1, ht.2.trans_lt hbT⟩
  have hmem (t : Icc a b) : MemLp (fun x => u (x,t.val)) 2 μ :=
    ((hu.2.2.2 R hR hR8 t.val (hsub t.property)).1).mono_measure
      (Measure.restrict_mono hDR le_rfl)
  let P : Icc a b → Lp ℝ 2 μ := fun t => (hmem t).toLp (fun x => u (x,t.val))
  have hP : Continuous P := by
    apply continuous_iff_continuousAt.mpr
    intro t
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
      (fun τ : Icc a b => fun x => u (x,τ.val)) hmem
      (fun x => u (x,t.val)) (hmem t)).mpr
    have hinc : Tendsto (Subtype.val : Icc a b → ℝ) (𝓝 t) (𝓝[Ico s T] t.val) := by
      apply tendsto_nhdsWithin_iff.mpr
      exact ⟨continuous_subtype_val.continuousAt.tendsto,
        Eventually.of_forall (fun τ => hsub τ.property)⟩
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((hu.2.2.2 R hR hR8 t.val (hsub t.property)).2.comp hinc)
    · intro τ
      exact bot_le
    · intro τ
      exact eLpNorm_mono_measure _ (Measure.restrict_mono hDR le_rfl)
  let c : Lp ℝ 2 μ := Lp.const 2 μ k
  have hc : c =ᵐ[μ] fun _ => k := Lp.coeFn_const 2 μ k
  have hprod : ∀ᵐ z ∂μ.prod (volume.restrict (Ioo a b)), k ≤ u z := by
    simpa only [μ, Measure.prod_restrict, ← Measure.volume_eq_prod] using horder
  have hs := Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := volume.restrict (Ioo a b)) (ν := μ)).quasiMeasurePreserving.ae hprod)
  have hclosed := PParabolic.Analysis.Internal.Analysis.order_closed_paths_of_ae hab (fun _ : Icc a b => c) P
    continuous_const hP (by
      have hs' : ∀ᵐ t ∂volume.comap (Subtype.val : Ioo a b → ℝ),
          ∀ᵐ x ∂μ, k ≤ u (x,t.val) := (ae_restrict_iff_subtype measurableSet_Ioo).mp hs
      filter_upwards [hs'] with t ht
      let τ : Icc a b := ⟨t.val, t.property.1.le, t.property.2.le⟩
      filter_upwards [ht, hc, (hmem τ).coeFn_toLp] with x hx hcx hpx
      change c x ≤ P τ x
      exact hcx.trans_le (hx.trans_eq hpx.symm))
  intro t ht
  let τ : Icc a b := ⟨t,ht⟩
  filter_upwards [hclosed τ, hc, (hmem τ).coeFn_toLp] with x hx hcx hpx
  exact hcx.symm.trans_le (hx.trans_eq hpx)

private theorem exists_first_dyadic_hot_radius {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1/16) :
    ∃ j : ℕ, (1/16 : ℝ) ≤ 2^j*r ∧ 2^j*r < 1/8 ∧
      ∀ i : ℕ, i < j → 2^i*r < 1/16 := by
  have hex : ∃ j : ℕ, (1/16 : ℝ) ≤ 2^j*r := by
    obtain ⟨j, hj⟩ := exists_nat_gt ((1/16 : ℝ)/r)
    have hpow : (j : ℝ) < (2 : ℝ)^j := by exact_mod_cast Nat.lt_two_pow_self
    exact ⟨j, ((div_lt_iff₀ hr).mp (hj.trans hpow)).le⟩
  let j := Nat.find hex
  have hj : (1/16 : ℝ) ≤ 2^j*r := Nat.find_spec hex
  have hmin (i : ℕ) (hi : i < j) : (2 : ℝ)^i*r < 1/16 :=
    lt_of_not_ge (Nat.find_min hex hi)
  refine ⟨j, hj, ?_, hmin⟩
  cases hj0 : j with
  | zero => simpa only [hj0, pow_zero, one_mul] using lt_of_le_of_lt hr1 (by norm_num : (1/16 : ℝ) < 1/8)
  | succ k =>
    have hk := hmin k (by omega)
    rw [pow_succ]
    nlinarith only [hk]

private theorem hot_ball_inside_eight {n : ℕ} {y : PParabolic.Space n} {r : ℝ}
    (hy : PParabolic.spatialLength y < 3) (hr : r ≤ 1/8) :
    {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 4*r} ⊆
      {x : PParabolic.Space n | PParabolic.spatialLength x < 8} := by
  have htri (x : PParabolic.Space n) : PParabolic.spatialLength x ≤ PParabolic.spatialLength (x-y)+PParabolic.spatialLength y := by
    have h := PParabolic.Regularity.LocalEnergy.Singular.mass_spatialLength_add_le (x-y) y
    simpa only [sub_add_cancel] using h
  intro x hx
  change PParabolic.spatialLength (x-y) < 4*r at hx
  change PParabolic.spatialLength x < 8
  have hfour : 4*r ≤ 1/2 := by nlinarith
  calc
    PParabolic.spatialLength x ≤ PParabolic.spatialLength (x-y)+PParabolic.spatialLength y := htri x
    _ < 4*r+3 := add_lt_add hx hy
    _ ≤ 1/2+3 := by nlinarith
    _ < 8 := by norm_num

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Hot.hot_full_seed_measure {n : ℕ} (y : PParabolic.Space n) (r L t : ℝ)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hstrict : ∀ᵐ x ∂volume.restrict
      {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < r}, L < u (x,t)) :
    ENNReal.ofReal (1/2:ℝ) *
        volume {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < r} ≤
      volume {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < r ∧ L < u (x,t)} := by
  let B : Set (PParabolic.Space n) := {x | PParabolic.spatialLength (x-y) < r}
  let S : Set (PParabolic.Space n) := {x | PParabolic.spatialLength (x-y) < r ∧ L < u (x,t)}
  have hBopen : IsOpen B := by
    have hc : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength (x-y)) := by
      simp only [PParabolic.Analysis.spatialLength_eq_norm]
      exact ((PParabolic.HilbertVec.ofVecL n).continuous.comp (continuous_id.sub continuous_const)).norm
    exact isOpen_Iio.preimage hc
  have hnull : volume (B \ S) = 0 := by
    have h := ae_iff.mp hstrict
    rw [Measure.restrict_apply' hBopen.measurableSet] at h
    have hset : B \ S = {x | u (x,t) ≤ L} ∩ B := by
      ext x
      constructor
      · intro hx
        refine ⟨?_, hx.1⟩
        rcases lt_or_ge L (u (x,t)) with hlt | hL
        · exact False.elim (hx.2 ⟨hx.1,hlt⟩)
        · exact hL
      · rintro ⟨hL,hxB⟩
        refine ⟨hxB,?_⟩
        rintro ⟨_,hlt⟩
        exact (not_lt_of_ge hL hlt)
    rw [hset]
    simpa [not_lt] using h
  have heq : volume S = volume B :=
    measure_eq_measure_of_null_sdiff (by
      intro x hx
      exact hx.1) hnull
  calc
    ENNReal.ofReal (1/2:ℝ) * volume B ≤ 1 * volume B :=
      mul_le_mul_of_nonneg_right (by norm_num : ENNReal.ofReal (1/2:ℝ) ≤ 1)
        (bot_le : (0:ENNReal) ≤ volume B)
    _ = volume B := one_mul _
    _ = volume S := heq.symm

private theorem hot_energy_term_succ {pval mu0 mustar N r : ℝ}
    (_hp : 2 < pval) (hmu0 : 0 < mu0) (hmustar : 0 < mustar)
    (hN : 0 < N) (hr : 0 < r)
    (i : ℕ) (hi : 1 ≤ i) :
    (mu0*mustar^i*N)^(2-pval) * ((2:ℝ)^(i+1)*r)^pval =
      ((2:ℝ)^pval * mustar^(2-pval)) *
        ((mu0*mustar^(i-1)*N)^(2-pval) * ((2:ℝ)^i*r)^pval) := by
  have hheight : mu0*mustar^i*N = mustar*(mu0*mustar^(i-1)*N) := by
    have hpw : mustar^i = mustar^(i-1)*mustar := by
      calc
        mustar^i = mustar^(i-1+1) := by congr 1; omega
        _ = mustar^(i-1)*mustar := by rw [pow_succ]
    rw [hpw]
    ring
  have hradius : (2:ℝ)^(i+1)*r = 2*((2:ℝ)^i*r) := by
    rw [pow_succ]
    ring
  rw [hheight, hradius, Real.mul_rpow (le_of_lt hmustar)
      (by positivity : 0 ≤ mu0*mustar^(i-1)*N),
    Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ))
      (by positivity : 0 ≤ (2:ℝ)^i*r)]
  ring

private theorem sum_Icc_one_eq_range {f : ℕ → ℝ} (j : ℕ) :
    (∑ i ∈ Finset.Icc 1 j, f i) = ∑ k ∈ Finset.range j, f (k+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

private theorem sum_Icc_geometric_bound {f : ℕ → ℝ} {lam : ℝ}
    (hlam : 1 < lam) (hf : ∀ i, 0 ≤ f i)
    (hrec : ∀ i, 1 ≤ i → f (i+1) = lam*f i) (j : ℕ) :
    (∑ i ∈ Finset.Icc 1 j, f i) ≤ f j * (lam/(lam-1)) := by
  induction j with
  | zero =>
      simp
      exact mul_nonneg (hf 0) (div_nonneg (by linarith [hlam])
        (le_of_lt (sub_pos.mpr hlam)))
  | succ j ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      by_cases hj : j = 0
      · subst j
        simp
        have hfactor : 1 ≤ lam/(lam-1) := by
          apply (le_div_iff₀ (sub_pos.mpr hlam)).2
          nlinarith
        nlinarith [mul_nonneg (hf 1) (sub_nonneg.mpr hfactor)]
      · have hjpos : 1 ≤ j := by omega
        calc
          (∑ i ∈ Finset.Icc 1 j, f i) + f (j+1) ≤
              f j * (lam/(lam-1)) + f (j+1) := add_le_add ih le_rfl
          _ = f (j+1) * (lam/(lam-1)) := by
            rw [hrec j hjpos]
            field_simp [ne_of_gt (sub_pos.mpr hlam)]
            ring

private theorem hot_fixed_stage_iteration {n : ℕ}
    (p : PParabolic.Exponent) {s T : ℝ}
    (u : PParabolic.Space n × ℝ → ℝ) (_G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (y : PParabolic.Space n)
    (hy : PParabolic.spatialLength y < 3) (Tstar muo mustar : ℝ)
    (hTstar : 0 < Tstar) (_hmustar_pos : 0 < mustar)
    (hmustar_lt : mustar < muo)
    (hone : ∀ r N t : ℝ, 0 < r → 0 < N → t ∈ Ico s T →
      {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 4*r} ⊆
        {x : PParabolic.Space n | PParabolic.spatialLength x < 8} →
      t+Tstar*N^(2-p.val)*r^p.val ≤ T →
      ENNReal.ofReal (1/2:ℝ)*volume {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < r} ≤
        volume {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < r ∧ N < u (x,t)} →
      (∀ᵐ z ∂volume.restrict
        ({x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 2*r} ×ˢ
          Ioo (t+Tstar*N^(2-p.val)*r^p.val/2) (t+Tstar*N^(2-p.val)*r^p.val)),
        muo*N ≤ u z) ∧
      (∀ τ ∈ Ioo (t+Tstar*N^(2-p.val)*r^p.val/2)
          (t+Tstar*N^(2-p.val)*r^p.val),
        ∀ᵐ x ∂volume.restrict {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 2*r},
          mustar*N < u (x,τ)))
    (j : ℕ) (radius height : ℕ → ℝ)
    (hrad_succ : ∀ i, radius (i+1) = 2*radius i)
    (hheight_succ : ∀ i, height (i+1) = mustar*height i)
    (hbound : ∀ i, i ≤ j → 0 < radius i ∧ radius i ≤ 1/8)
    (hheight_pos : ∀ i, i ≤ j → 0 < height i)
    (t : ℝ) (ht : t ∈ Ico s T)
    (hseed : ENNReal.ofReal (1/2:ℝ)*
        volume {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < radius 0} ≤
      volume {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < radius 0 ∧ height 0 < u (x,t)})
    (hbudget : (∑ k ∈ Finset.range (j+1),
        Tstar*height k^(2-p.val)*radius k^p.val) ≤ T-t) :
    ∃ a b : ℝ, t < a ∧ a < b ∧
      b ≤ t + ∑ k ∈ Finset.range (j+1),
        Tstar*height k^(2-p.val)*radius k^p.val ∧
      ∀ᵐ z ∂volume.restrict
        ({x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 2*radius j} ×ˢ Ioo a b),
        height (j+1) < u z := by
  induction j generalizing radius height t with
  | zero =>
      let d0 := Tstar*height 0^(2-p.val)*radius 0^p.val
      have hr := hbound 0 (by omega)
      have hN := hheight_pos 0 (by omega)
      have hcostpos : 0 < d0 :=
        mul_pos (mul_pos hTstar (Real.rpow_pos_of_pos hN _))
          (Real.rpow_pos_of_pos hr.1 _)
      have hbudget0 : d0 ≤ T-t := by
        simpa [d0] using hbudget
      have hwindow : t+d0 ≤ T := by
        linarith
      have hstage := hone (radius 0) (height 0) t hr.1 hN ht
        (hot_ball_inside_eight hy hr.2) hwindow hseed
      refine ⟨t+d0/2, t+d0, ?_, ?_, ?_, ?_⟩
      · linarith
      · linarith
      · simp [d0]
      · have horder := hstage.1
        have hlt := mul_lt_mul_of_pos_right hmustar_lt hN
        filter_upwards [horder] with z hz
        simpa [hheight_succ 0] using hlt.trans_le hz
  | succ j ih =>
      let d0 := Tstar*height 0^(2-p.val)*radius 0^p.val
      have hr0 := hbound 0 (by omega)
      have hheight0 : 0 < height 0 := hheight_pos 0 (by omega)
      let tail := ∑ k ∈ Finset.range (j+1),
        Tstar*height (k+1)^(2-p.val)*radius (k+1)^p.val
      have hd0 : 0 < d0 := by
        dsimp [d0]
        exact mul_pos (mul_pos hTstar (Real.rpow_pos_of_pos hheight0 _))
          (Real.rpow_pos_of_pos hr0.1 _)
      have hsplit : (∑ k ∈ Finset.range (j+1+1),
          Tstar*height k^(2-p.val)*radius k^p.val) = d0+tail := by
        dsimp [d0,tail]
        rw [Finset.sum_range_succ']
        simp [add_comm]
      have hbudget' : d0+tail ≤ T-t := by
        rw [← hsplit]
        exact hbudget
      have htail_nonneg : 0 ≤ tail := by
        apply Finset.sum_nonneg
        intro k hk
        have hklt : k < j+1 := Finset.mem_range.mp hk
        have hk' : k+1 ≤ j+1 := by omega
        have hh := hbound (k+1) hk'
        have hNk := hheight_pos (k+1) hk'
        exact mul_pos (mul_pos hTstar (Real.rpow_pos_of_pos hNk _))
          (Real.rpow_pos_of_pos hh.1 _) |>.le
      have hfirstbudget : t+d0 ≤ T := by linarith
      let tnext := t+d0*(3/4:ℝ)
      have htnext_interval : tnext ∈ Ioo (t+d0/2) (t+d0) := by
        dsimp [tnext]
        constructor <;> nlinarith [hd0]
      have htnext : tnext ∈ Ico s T := by
        refine ⟨?_, ?_⟩
        · exact le_trans ht.1 (le_of_lt (by dsimp [tnext]; nlinarith [hd0]))
        · have : tnext < t+d0 := by dsimp [tnext]; nlinarith [hd0]
          exact this.trans_le hfirstbudget
      have hstage := hone (radius 0) (height 0) t hr0.1
        hheight0 ht (hot_ball_inside_eight hy hr0.2) hfirstbudget hseed
      have hnextStrict := hstage.2 tnext htnext_interval
      have hseed' : ENNReal.ofReal (1/2:ℝ)*
          volume {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < radius 1} ≤
        volume {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < radius 1 ∧ height 1 < u (x,tnext)} := by
        have hstrict' : ∀ᵐ x ∂volume.restrict
            {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < radius 1}, height 1 < u (x,tnext) := by
          have hEqR : radius 1 = 2*radius 0 := hrad_succ 0
          have hEqH : height 1 = mustar*height 0 := hheight_succ 0
          simpa [hEqR,hEqH] using hnextStrict
        exact PParabolic.Regularity.Internal.LocalEnergy.Hot.hot_full_seed_measure y (radius 1) (height 1) tnext u hstrict'
      have hradius' : ∀ i, (fun k => radius (k+1)) (i+1) =
          2*(fun k => radius (k+1)) i := by
        intro i
        simpa using hrad_succ (i+1)
      have hheight' : ∀ i, (fun k => height (k+1)) (i+1) =
          mustar*(fun k => height (k+1)) i := by
        intro i
        simpa using hheight_succ (i+1)
      have hbound' : ∀ i, i ≤ j → 0 < radius (i+1) ∧ radius (i+1) ≤ 1/8 := by
        intro i hi
        exact hbound (i+1) (by omega)
      have hheight_pos' : ∀ i, i ≤ j → 0 < height (i+1) := by
        intro i hi
        exact hheight_pos (i+1) (by omega)
      have htail_budget : tail ≤ T-tnext := by
        have htail' : tail ≤ T-t-d0 := by linarith
        dsimp [tnext]
        linarith
      obtain ⟨a,b,hta,hab,hb,horder⟩ := ih
        (radius := fun k => radius (k+1)) (height := fun k => height (k+1))
        hradius' hheight' hbound' hheight_pos' tnext htnext hseed' htail_budget
      refine ⟨a,b,?_,hab,?_,horder⟩
      · have htnext_gt : t < tnext := by dsimp [tnext]; nlinarith [hd0]
        exact htnext_gt.trans hta
      · have htnext_le : tnext ≤ t+d0 := by dsimp [tnext]; nlinarith [hd0]
        calc
          b ≤ tnext+tail := hb
          _ ≤ t+d0+tail := by nlinarith [htnext_le]
          _ = t + ∑ k ∈ Finset.range (j+1+1),
              Tstar*height k^(2-p.val)*radius k^p.val := by rw [hsplit]; ring

-- The actual plateau and its time bound are produced; an assumed clock bound
-- on arbitrary step times would be only an algebraic component of the iteration.
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Hot.dyadic_hot_stage (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ Tstar μstar θ : ℝ,
      0 < Tstar ∧ 0 < μstar ∧ μstar ≤ 1/2 ∧
      θ = -Real.log μstar / Real.log 2 ∧ 0 < θ ∧
      1 < (2:ℝ)^p.val * μstar^(2-p.val) ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∃ Tδ μδ c1 C Aδ : ℝ,
      0 < Tδ ∧ 0 < μδ ∧ μδ ≤ 1/2 ∧ 0 < c1 ∧ 0 < C ∧ 0 < Aδ ∧
      ∀ (y : PParabolic.Space n), PParabolic.spatialLength y < 3 → ∀ r N H0 s : ℝ,
      0 < r → r ≤ 1/16 → 0 < H0 → H0 ≤ N*r^θ →
      ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p s (s+Aδ*H0^(2-p.val)) u G →
      ENNReal.ofReal δ * volume {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < r} ≤
        volume {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < r ∧ N < u (x,s)} →
      ∃ j : ℕ,
        (1/16:ℝ) ≤ (2:ℝ)^j*r ∧ (2:ℝ)^j*r < 1/8 ∧
        (∀ i : ℕ, i < j → (2:ℝ)^i*r < 1/16) ∧
        let R := (2:ℝ)^j*r
        let H := μδ*μstar^j*N
        let clock := Tδ*N^(2-p.val)*r^p.val +
          Tstar * ∑ i ∈ Finset.Icc 1 j,
            (μδ*μstar^(i-1)*N)^(2-p.val)*((2:ℝ)^i*r)^p.val
        μstar^j = (2:ℝ)^(-(j:ℝ)*θ) ∧
        μstar^j = r^θ*R^(-θ) ∧ c1*N*r^θ ≤ H ∧
        (∀ i : ℕ, 1 ≤ i → i < j →
          (μδ*μstar^i*N)^(2-p.val)*((2:ℝ)^(i+1)*r)^p.val =
            ((2:ℝ)^p.val*μstar^(2-p.val)) *
              ((μδ*μstar^(i-1)*N)^(2-p.val)*((2:ℝ)^i*r)^p.val)) ∧
        clock ≤ C*H^(2-p.val) ∧ clock < Aδ*H0^(2-p.val) ∧
        ∃ a b : ℝ, s < a ∧ a < b ∧ b ≤ s+clock ∧
          (∀ᵐ z ∂volume.restrict
            ({x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 2*R} ×ˢ Ioo a b), H < u z) := by
  obtain ⟨Tstar, muoStar, mustar, theta, hTstar, hmuoStar,
      hmustarEq, hmustar, hmustarHalf, hthetaEq, hthetaPos,
      hstarAll⟩ := PParabolic.Regularity.Internal.LocalEnergy.Hot.exists_scaled_one_step_expansion n hn p hp (1/2:ℝ)
        (by norm_num) (by norm_num)
  have hstarExp : 1 < (2:ℝ)^p.val * mustar^(2-p.val) := by
    have htwo : 1 < (2:ℝ)^p.val := Real.one_lt_rpow (by norm_num) (by linarith)
    have hmu : 1 < mustar^(2-p.val) :=
      Real.one_lt_rpow_of_pos_of_lt_one_of_neg hmustar
        (by linarith [hmustarHalf]) (by linarith [hp])
    have haux : 0 < ((2:ℝ)^p.val-1)*mustar^(2-p.val) :=
      mul_pos (sub_pos.mpr htwo) (Real.rpow_pos_of_pos hmustar _)
    have heq : (2:ℝ)^p.val*mustar^(2-p.val)-1 =
        ((2:ℝ)^p.val-1)*mustar^(2-p.val) + (mustar^(2-p.val)-1) := by ring
    nlinarith [haux]
  refine ⟨Tstar, mustar, theta, hTstar, hmustar, hmustarHalf,
    hthetaEq, hthetaPos, hstarExp, ?_⟩
  intro δ hδ hδ1
  obtain ⟨Tδ, muoDelta, mudelta, thetaDelta, hTdelta, hmuoDelta,
      hmudeltaEq, hmudelta, hmudeltaHalf, hthetaDeltaEq,
      hthetaDeltaPos, hdeltaAll⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Hot.exists_scaled_one_step_expansion n hn p hp δ hδ hδ1
  have hmuDelta_lt : mudelta < muoDelta := by
    rw [hmudeltaEq]
    exact (PParabolic.Regularity.Internal.LocalEnergy.Hot.safe_loss_constants muoDelta hmuoDelta).2.2.1
  have hmuStar_lt : mustar < muoStar := by
    rw [hmustarEq]
    exact (PParabolic.Regularity.Internal.LocalEnergy.Hot.safe_loss_constants muoStar hmuoStar).2.2.1
  let c1 : ℝ := mudelta
  let lam : ℝ := (2:ℝ)^p.val * mustar^(2-p.val)
  let C : ℝ := Tδ*mudelta^(p.val-2) + Tstar*lam/(lam-1)
  let Aδ : ℝ := (C+1)*c1^(2-p.val)
  have hCpos : 0 < C := by
    dsimp [C,lam]
    positivity
  have hApos : 0 < Aδ := by
    dsimp [Aδ]
    positivity
  refine ⟨Tδ, mudelta, c1, C, Aδ, hTdelta, hmudelta,
    hmudeltaHalf, ?_, hCpos, hApos, ?_⟩
  · simpa [c1] using hmudelta
  · intro y hy r N H0 s hr hr16 hH0 hH0N u G hu hseed
    let T : ℝ := s+Aδ*H0^(2-p.val)
    have huT : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p s T u G := hu
    have hN : 0 < N := by
      by_contra hnN
      have hNle : N ≤ 0 := le_of_not_gt hnN
      have hrtheta : 0 < r^theta := Real.rpow_pos_of_pos hr _
      have hprod : N*r^theta ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hNle hrtheta.le
      linarith [hH0N]
    have hball : {x : PParabolic.Space n | PParabolic.spatialLength (x-y)<4*r} ⊆
        {x : PParabolic.Space n | PParabolic.spatialLength x<8} :=
      Wiener.LocalEnergy.Hot.hot_ball_inside_eight hy (by nlinarith [hr16])
    obtain ⟨j,hjlo,hjhi,hjearlier⟩ := Wiener.LocalEnergy.Hot.exists_first_dyadic_hot_radius hr hr16
    let R : ℝ := (2:ℝ)^j*r
    let H : ℝ := mudelta*mustar^j*N
    let E : ℕ → ℝ := fun i =>
      (mudelta*mustar^(i-1)*N)^(2-p.val)*((2:ℝ)^i*r)^p.val
    let d0 : ℝ := Tδ*N^(2-p.val)*r^p.val
    let fixedClock : ℝ := Tstar*∑ i ∈ Finset.Icc 1 j, E i
    let clock : ℝ := d0+fixedClock
    have hbasepow : (2:ℝ)^(-theta) = mustar := by
      apply (Real.mul_log_eq_log_iff (by norm_num) hmustar).mp
      rw [hthetaEq]
      have hlog2 : Real.log (2:ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
      field_simp [hlog2]
    have hmuNat : mustar^j = (2:ℝ)^(-(j:ℝ)*theta) := by
      calc
        mustar^j = ((2:ℝ)^(-theta))^j := by rw [hbasepow]
        _ = (2:ℝ)^((-theta)*(j:ℝ)) := by
          rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2) (-theta) j]
        _ = (2:ℝ)^(-(j:ℝ)*theta) := by congr 1; ring
    have hmuR : mustar^j = r^theta*R^(-theta) := by
      dsimp [R]
      rw [Real.mul_rpow (by positivity : 0 ≤ (2:ℝ)^j) hr.le]
      have hrcancel : r^theta*r^(-theta) = 1 := by
        rw [← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero]
      calc
        mustar^j = (2:ℝ)^(-(j:ℝ)*theta) := hmuNat
        _ = ((2:ℝ)^j)^(-theta) := by
          rw [← Real.rpow_natCast (2:ℝ) j,
            ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2) (j:ℝ) (-theta)]
          congr 1; ring
        _ = r^theta*(((2:ℝ)^j)^(-theta)*r^(-theta)) := by
          calc
            ((2:ℝ)^j)^(-theta) = ((2:ℝ)^j)^(-theta)*(r^theta*r^(-theta)) := by
              simp [hrcancel]
            _ = r^theta*(((2:ℝ)^j)^(-theta)*r^(-theta)) := by ring
    have hRpos : 0 < R := by dsimp [R]; positivity
    have hRlt : R < 1/8 := hjhi
    have hRpow : 1 < R^(-theta) :=
      Real.one_lt_rpow_of_pos_of_lt_one_of_neg hRpos (by linarith [hRlt])
        (by linarith [hthetaPos])
    have hHpos : 0 < H := by dsimp [H]; positivity
    have hHlower : c1*N*r^theta ≤ H := by
      have hx : 0 < mudelta*N*r^theta := by positivity
      have hmul : mudelta*N*r^theta < (mudelta*N*r^theta)*R^(-theta) := by
        nlinarith [mul_lt_mul_of_pos_left hRpow hx]
      calc
        c1*N*r^theta = mudelta*N*r^theta := by simp [c1]
        _ ≤ (mudelta*N*r^theta)*R^(-theta) := hmul.le
        _ = H := by dsimp [H]; rw [hmuR]; ring
    have hneg : 2-p.val < 0 := by linarith [hp]
    have hmustar_le_one : mustar ≤ 1 := by linarith [hmustarHalf]
    have hmustar_pow_le_one : ∀ k : ℕ, mustar^k ≤ 1 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
          rw [pow_succ]
          calc
            mustar^k*mustar ≤ 1*1 :=
              mul_le_mul ih hmustar_le_one (by positivity) (by norm_num)
            _ = 1 := by ring
    have hHle : H ≤ mudelta*N := by
      calc
        H = (mudelta*N)*mustar^j := by dsimp [H]; ring
        _ ≤ (mudelta*N)*1 :=
          mul_le_mul_of_nonneg_left (hmustar_pow_le_one j) (by positivity)
        _ = mudelta*N := by ring
    have hrpow_le_one : r^p.val ≤ 1 := by
      calc
        r^p.val ≤ (1:ℝ)^p.val :=
          Real.rpow_le_rpow hr.le (hr16.trans (by norm_num)) (by linarith [hp])
        _ = 1 := by simp
    have hRpow_le_one : R^p.val ≤ 1 := by
      calc
        R^p.val ≤ (1:ℝ)^p.val :=
          Real.rpow_le_rpow hRpos.le (by linarith [hRlt]) (by linarith [hp])
        _ = 1 := by simp
    have hscale : mudelta^(p.val-2)*(mudelta*N)^(2-p.val) = N^(2-p.val) := by
      calc
        mudelta^(p.val-2)*(mudelta*N)^(2-p.val) =
            (mudelta^(p.val-2)*mudelta^(2-p.val))*N^(2-p.val) := by
          rw [Real.mul_rpow (le_of_lt hmudelta) (le_of_lt hN)]
          ring
        _ = N^(2-p.val) := by
          rw [← Real.rpow_add hmudelta]
          have he : p.val-2+(2-p.val)=0 := by ring
          rw [he, Real.rpow_zero]
          ring
    have hbase_rpow : (mudelta*N)^(2-p.val) ≤ H^(2-p.val) :=
      Real.rpow_le_rpow_of_nonpos hHpos hHle (le_of_lt hneg)
    have hinner : N^(2-p.val) ≤ mudelta^(p.val-2)*H^(2-p.val) := by
      calc
        N^(2-p.val) = mudelta^(p.val-2)*(mudelta*N)^(2-p.val) := hscale.symm
        _ ≤ mudelta^(p.val-2)*H^(2-p.val) :=
          mul_le_mul_of_nonneg_left hbase_rpow (by positivity)
    have hNrpow : N^(2-p.val)*r^p.val ≤ N^(2-p.val) := by
      calc
        N^(2-p.val)*r^p.val ≤ N^(2-p.val)*1 :=
          mul_le_mul_of_nonneg_left hrpow_le_one (by positivity)
        _ = N^(2-p.val) := by ring
    have hfirst : d0 ≤ Tδ*mudelta^(p.val-2)*H^(2-p.val) := by
      dsimp [d0]
      calc
        Tδ*N^(2-p.val)*r^p.val = Tδ*(N^(2-p.val)*r^p.val) := by ring
        _ ≤ Tδ*N^(2-p.val) := mul_le_mul_of_nonneg_left hNrpow (le_of_lt hTdelta)
        _ ≤ Tδ*(mudelta^(p.val-2)*H^(2-p.val)) :=
          mul_le_mul_of_nonneg_left hinner (le_of_lt hTdelta)
        _ = Tδ*mudelta^(p.val-2)*H^(2-p.val) := by ring
    have hEpos : ∀ i : ℕ, 0 < E i := by
      intro i
      dsimp [E]
      positivity
    have hErec : ∀ i : ℕ, 1 ≤ i → E (i+1) = lam*E i := by
      intro i hi
      simpa [E, lam] using Wiener.LocalEnergy.Hot.hot_energy_term_succ hp hmudelta hmustar hN hr i hi
    have hgeom : (∑ i ∈ Finset.Icc 1 j, E i) ≤ E j*(lam/(lam-1)) :=
      Wiener.LocalEnergy.Hot.sum_Icc_geometric_bound hstarExp (fun i => (hEpos i).le) hErec j
    have hEj_le : E j ≤ H^(2-p.val) := by
      by_cases hjzero : j = 0
      · subst j
        simpa [E, H] using (calc
          (mudelta*N)^(2-p.val)*r^p.val ≤ (mudelta*N)^(2-p.val)*1 :=
            mul_le_mul_of_nonneg_left hrpow_le_one (by positivity)
          _ = (mudelta*N)^(2-p.val) := by ring)
      · have hjpos : 1 ≤ j := by omega
        have hpow : mustar^j = mustar^(j-1)*mustar := by
          calc
            mustar^j = mustar^(j-1+1) := by congr 1; omega
            _ = mustar^(j-1)*mustar := by rw [pow_succ]
        have hHprev : H ≤ mudelta*mustar^(j-1)*N := by
          calc
            H = (mudelta*mustar^(j-1)*N)*mustar := by
              dsimp [H]
              rw [hpow]
              ring
            _ ≤ (mudelta*mustar^(j-1)*N)*1 :=
              mul_le_mul_of_nonneg_left hmustar_le_one (by positivity)
            _ = mudelta*mustar^(j-1)*N := by ring
        have hpowle := Real.rpow_le_rpow_of_nonpos hHpos hHprev (le_of_lt hneg)
        have hEjR : E j ≤ H^(2-p.val)*R^p.val := by
          dsimp [E, R]
          exact mul_le_mul_of_nonneg_right hpowle (by positivity)
        calc
          E j ≤ H^(2-p.val)*R^p.val := hEjR
          _ ≤ H^(2-p.val)*1 :=
            mul_le_mul_of_nonneg_left hRpow_le_one (by positivity)
          _ = H^(2-p.val) := by ring
    have hfixed : fixedClock ≤ Tstar*(lam/(lam-1))*H^(2-p.val) := by
      dsimp [fixedClock]
      calc
        Tstar*(∑ i ∈ Finset.Icc 1 j, E i) ≤ Tstar*(E j*(lam/(lam-1))) :=
          mul_le_mul_of_nonneg_left hgeom hTstar.le
        _ ≤ Tstar*(H^(2-p.val)*(lam/(lam-1))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hEj_le (by positivity)) hTstar.le
        _ = Tstar*(lam/(lam-1))*H^(2-p.val) := by ring
    have hclockBound : clock ≤ C*H^(2-p.val) := by
      calc
        clock = d0+fixedClock := by rfl
        _ ≤ Tδ*mudelta^(p.val-2)*H^(2-p.val) +
            (Tstar*(lam/(lam-1)))*H^(2-p.val) := add_le_add hfirst hfixed
        _ = C*H^(2-p.val) := by dsimp [C]; ring
    have hH0le : c1*H0 ≤ H := by
      calc
        c1*H0 ≤ c1*(N*r^theta) :=
          mul_le_mul_of_nonneg_left hH0N (by dsimp [c1]; positivity)
        _ = c1*N*r^theta := by ring
        _ ≤ H := hHlower
    have hscaledPow : H^(2-p.val) ≤ c1^(2-p.val)*H0^(2-p.val) := by
      calc
        H^(2-p.val) ≤ (c1*H0)^(2-p.val) :=
          Real.rpow_le_rpow_of_nonpos (mul_pos (by dsimp [c1]; exact hmudelta) hH0)
            hH0le (le_of_lt hneg)
        _ = c1^(2-p.val)*H0^(2-p.val) :=
          Real.mul_rpow (by dsimp [c1]; positivity) (le_of_lt hH0)
    have hclocklt : clock < Aδ*H0^(2-p.val) := by
      have hfactor : 0 < c1^(2-p.val)*H0^(2-p.val) := by positivity
      calc
        clock ≤ C*(c1^(2-p.val)*H0^(2-p.val)) :=
          hclockBound.trans (mul_le_mul_of_nonneg_left hscaledPow hCpos.le)
        _ < (C+1)*(c1^(2-p.val)*H0^(2-p.val)) :=
          mul_lt_mul_of_pos_right (by linarith) hfactor
        _ = Aδ*H0^(2-p.val) := by dsimp [Aδ]; ring
    have hd0pos : 0 < d0 := by
      dsimp [d0]
      exact mul_pos (mul_pos hTdelta (Real.rpow_pos_of_pos hN _))
        (Real.rpow_pos_of_pos hr _)
    have hfixedNonneg : 0 ≤ fixedClock := by
      dsimp [fixedClock]
      apply mul_nonneg (le_of_lt hTstar)
      apply Finset.sum_nonneg
      intro i hi
      exact (hEpos i).le
    have hd0leclock : d0 ≤ clock := by
      dsimp [clock]
      linarith
    have hdeltaBudget : s+d0 ≤ T := by
      dsimp [T]
      linarith
    have hdeltaStage := hdeltaAll s T u G huT y r N s hr hN
      ⟨le_rfl, by linarith [hd0pos, hdeltaBudget]⟩ hball hdeltaBudget hseed
    have hone : ∀ r' N' t' : ℝ, 0 < r' → 0 < N' → t' ∈ Ico s T →
        {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 4*r'} ⊆
          {x : PParabolic.Space n | PParabolic.spatialLength x < 8} →
        t'+Tstar*N'^(2-p.val)*r'^p.val ≤ T →
        ENNReal.ofReal (1/2:ℝ)*volume
          {x : PParabolic.Space n | PParabolic.spatialLength (x-y)<r'} ≤
          volume {x : PParabolic.Space n | PParabolic.spatialLength (x-y)<r' ∧ N'<u (x,t')} →
        (∀ᵐ z ∂volume.restrict
          ({x : PParabolic.Space n | PParabolic.spatialLength (x-y)<2*r'} ×ˢ
            Ioo (t'+Tstar*N'^(2-p.val)*r'^p.val/2)
              (t'+Tstar*N'^(2-p.val)*r'^p.val)), muoStar*N'≤u z) ∧
        (∀ τ ∈ Ioo (t'+Tstar*N'^(2-p.val)*r'^p.val/2)
            (t'+Tstar*N'^(2-p.val)*r'^p.val),
          ∀ᵐ x ∂volume.restrict {x : PParabolic.Space n | PParabolic.spatialLength (x-y)<2*r'},
            mustar*N'<u (x,τ)) := by
      intro r' N' t' hr' hN' ht' hball' hbudget' hseed'
      exact hstarAll s T u G huT y r' N' t' hr' hN' ht' hball' hbudget' hseed'
    refine ⟨j, hjlo, hjhi, hjearlier, ?_⟩
    refine ⟨hmuNat, hmuR, hHlower, ?_, hclockBound, hclocklt, ?_⟩
    · intro i hi _hij
      simpa [E, lam] using Wiener.LocalEnergy.Hot.hot_energy_term_succ hp hmudelta hmustar hN hr i hi
    · by_cases hjzero : j = 0
      · subst j
        have hdeltaStrict : mudelta*N < muoDelta*N :=
          mul_lt_mul_of_pos_right hmuDelta_lt hN
        refine ⟨s+d0/2, s+d0, ?_, ?_, ?_, ?_⟩
        · linarith [hd0pos]
        · linarith [hd0pos]
        · exact add_le_add_right hd0leclock s
        · have hdeltaFirst : ∀ᵐ z ∂volume.restrict
              ({x : PParabolic.Space n | PParabolic.spatialLength (x-y)<2*R} ×ˢ
                Ioo (s+d0/2) (s+d0)), muoDelta*N≤u z := by
            simpa [R, d0] using hdeltaStage.1
          filter_upwards [hdeltaFirst] with z hz
          have hHstrict : H < muoDelta*N := by simpa [H] using hdeltaStrict
          simpa [R, H] using hHstrict.trans_le hz
      · have hjpos : 1 ≤ j := by omega
        let tnext : ℝ := s+d0*(3/4:ℝ)
        have htnextWindow : tnext ∈ Ioo (s+d0/2) (s+d0) := by
          constructor
          · change s+d0*(3/4:ℝ) > s+d0/2
            nlinarith only [hd0pos]
          · change s+d0*(3/4:ℝ) < s+d0
            nlinarith only [hd0pos]
        have htnextIco : tnext ∈ Ico s T := by
          refine ⟨?_, ?_⟩
          · change s ≤ s+d0*(3/4:ℝ)
            nlinarith only [hd0pos]
          · have htnext_lt : tnext < s+d0 := by
              change s+d0*(3/4:ℝ) < s+d0
              nlinarith only [hd0pos]
            exact htnext_lt.trans_le hdeltaBudget
        have hdeltaSlice : ∀ᵐ x ∂volume.restrict
            {x : PParabolic.Space n | PParabolic.spatialLength (x-y)<2*r}, mudelta*N<u (x,tnext) := by
          simpa [d0] using hdeltaStage.2 tnext htnextWindow
        have hseedStart : ENNReal.ofReal (1/2:ℝ)*
            volume {x : PParabolic.Space n | PParabolic.spatialLength (x-y)<2*r} ≤
          volume {x : PParabolic.Space n | PParabolic.spatialLength (x-y)<2*r ∧ mudelta*N<u (x,tnext)} :=
          PParabolic.Regularity.Internal.LocalEnergy.Hot.hot_full_seed_measure y (2*r) (mudelta*N) tnext u hdeltaSlice
        let radius : ℕ → ℝ := fun k => (2:ℝ)^(k+1)*r
        let height : ℕ → ℝ := fun k => mudelta*mustar^k*N
        have hrad : ∀ i, radius (i+1) = 2*radius i := by
          intro i
          dsimp [radius]
          rw [pow_succ]
          ring
        have hheight : ∀ i, height (i+1) = mustar*height i := by
          intro i
          dsimp [height]
          rw [pow_succ]
          ring
        have hbound : ∀ i, i ≤ j-1 → 0 < radius i ∧ radius i ≤ 1/8 := by
          intro i hi
          have hie : i+1 ≤ j := by omega
          have hpow : (2:ℝ)^(i+1) ≤ (2:ℝ)^j :=
            by exact_mod_cast Nat.pow_le_pow_right (by norm_num : 0 < 2) hie
          constructor
          · dsimp [radius]
            positivity
          · calc
              radius i = (2:ℝ)^(i+1)*r := rfl
              _ ≤ (2:ℝ)^j*r := mul_le_mul_of_nonneg_right hpow hr.le
              _ = R := by rfl
              _ ≤ 1/8 := hjhi.le
        have hheightpos : ∀ i, i ≤ j-1 → 0 < height i := by
          intro i hi
          dsimp [height]
          positivity
        have hsumChain :
            (∑ k ∈ Finset.range j,
              Tstar*height k^(2-p.val)*radius k^p.val) = fixedClock := by
          calc
            (∑ k ∈ Finset.range j,
                Tstar*height k^(2-p.val)*radius k^p.val) =
                Tstar*(∑ k ∈ Finset.range j,
                  height k^(2-p.val)*radius k^p.val) := by
              calc
                _ = ∑ k ∈ Finset.range j,
                    Tstar*(height k^(2-p.val)*radius k^p.val) := by
                  apply Finset.sum_congr rfl
                  intro k hk
                  ring
                _ = Tstar*(∑ k ∈ Finset.range j,
                    height k^(2-p.val)*radius k^p.val) := by rw [Finset.mul_sum]
            _ = Tstar*(∑ i ∈ Finset.Icc 1 j, E i) := by
              congr 1
              rw [Wiener.LocalEnergy.Hot.sum_Icc_one_eq_range (f := E) j]
              apply Finset.sum_congr rfl
              intro k hk
              simp [E, radius, height]
            _ = fixedClock := by rfl
        have hfixedBudget : fixedClock ≤ T-tnext := by
          dsimp [tnext, clock]
          linarith [hclocklt, hd0pos]
        have hiterBudget :
            (∑ k ∈ Finset.range ((j-1)+1),
              Tstar*height k^(2-p.val)*radius k^p.val) ≤ T-tnext := by
          rw [Nat.sub_add_cancel hjpos]
          rw [hsumChain]
          exact hfixedBudget
        have hseedIter : ENNReal.ofReal (1/2:ℝ)*
            volume {x : PParabolic.Space n | PParabolic.spatialLength (x-y)<radius 0} ≤
          volume {x : PParabolic.Space n | PParabolic.spatialLength (x-y)<radius 0 ∧ height 0<u (x,tnext)} := by
          simpa [radius, height] using hseedStart
        obtain ⟨a,b,hta,hab,hb,horder⟩ :=
          Wiener.LocalEnergy.Hot.hot_fixed_stage_iteration (n := n) p (s := s) (T := T) u G y hy
            Tstar muoStar mustar hTstar hmustar hmuStar_lt hone (j-1)
            radius height hrad hheight hbound hheightpos tnext htnextIco hseedIter hiterBudget
        have htail :
            (∑ k ∈ Finset.range ((j-1)+1),
              Tstar*height k^(2-p.val)*radius k^p.val) = fixedClock := by
          simpa [Nat.sub_add_cancel hjpos] using hsumChain
        have hlastR : radius (j-1) = R := by
          simp [radius, R, Nat.sub_add_cancel hjpos]
        refine ⟨a,b,?_,hab,?_,?_⟩
        · exact (show s < tnext by
            dsimp [tnext]
            linarith [hd0pos]).trans hta
        · calc
            b ≤ tnext + fixedClock := by rw [← htail]; exact hb
            _ ≤ s+clock := by
              dsimp [tnext, clock]
              linarith [hd0pos]
        · have horderR := horder
          rw [hlastR] at horderR
          simpa [height, H, Nat.sub_add_cancel hjpos] using horderR


end Wiener.LocalEnergy.Hot
