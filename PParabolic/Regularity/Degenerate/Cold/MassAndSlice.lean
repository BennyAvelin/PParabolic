/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Hot.OneStep
public import PParabolic.Regularity.Hot.Delayed
public import PParabolic.Regularity.Degenerate.ColdTailMoment
public import PParabolic.Regularity.Continuity.LocalSourceBounds
public import PParabolic.Regularity.Degenerate.PlateauBoundaryLayer
public import PParabolic.Regularity.Degenerate.PlateauComplement
public import PParabolic.Regularity.Degenerate.PersistenceComposition
import PParabolic.Regularity.Degenerate.Cold.Mass
import PParabolic.Regularity.Degenerate.Cold.Moments
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Degenerate
end Wiener.LocalEnergy.Degenerate

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace Wiener.LocalEnergy.Degenerate

local notation3 "coldTail" => (fun {n : ℕ} (p sigma : ℝ) (u : PParabolic.Space n × ℝ → ℝ) =>
  ∀ k : ℝ, (8 : ℝ)^(1/sigma) ≤ k →
    ∀ᵐ t ∂volume.restrict (Ioo 0 ((2 : ℝ)^p)),
      volume {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall 2 ∧ 8*k^(1+sigma) < u (x,t)} ≤
        ENNReal.ofReal (8*k^(-sigma))*volume (PParabolic.euclideanBall (n := n) 2))

private theorem hc_superlevel_mass_lower {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ) (E : Set α)
    (K N : ℝ) (hE : NullMeasurableSet E μ) (hInt : Integrable f μ)
    (hMass : K ≤ ∫ x, f x ∂μ) (hN : N * (μ Set.univ).toReal = K/2)
    (hN0 : 0 ≤ N) (hLow : ∀ᵐ x ∂μ, x ∉ E → f x ≤ N) :
    K/2 ≤ ∫ x in E, f x ∂μ := by
  let F := toMeasurable μ E
  have hF : MeasurableSet F := measurableSet_toMeasurable μ E
  have hEq : F =ᵐ[μ] E := NullMeasurableSet.toMeasurable_ae_eq hE
  have hLowRestr : ∀ᵐ x ∂μ.restrict Fᶜ, x ∉ E → f x ≤ N := by
    apply ae_iff.mpr
    apply le_antisymm
    · calc
        (μ.restrict Fᶜ) {x | ¬ (x ∉ E → f x ≤ N)} ≤ μ {x | ¬ (x ∉ E → f x ≤ N)} :=
          Measure.restrict_apply_le Fᶜ _
        _ = 0 := (ae_iff.mp hLow)
    · exact zero_le
  have hEqRestr : F =ᵐ[μ.restrict Fᶜ] E := by
    apply ae_iff.mpr
    apply le_antisymm
    · calc
        (μ.restrict Fᶜ) {x | ¬ (F x = E x)} ≤ μ {x | ¬ (F x = E x)} :=
          Measure.restrict_apply_le Fᶜ _
        _ = 0 := (ae_iff.mp hEq)
    · exact zero_le
  have hLowAE : ∀ᵐ x ∂μ.restrict Fᶜ, f x ≤ N := by
    filter_upwards [hLowRestr, hEqRestr, ae_restrict_mem (MeasurableSet.compl hF)]
      with x hlow hEqx hFc
    have hnot : x ∉ E := by
      intro hx
      exact hFc ((Iff.of_eq hEqx).mpr hx)
    exact hlow hnot
  have hLowInt := integral_mono_ae
    (hInt.mono_measure Measure.restrict_le_self) (integrable_const N) hLowAE
  have hLowSet : (∫ x in Fᶜ, f x ∂μ) ≤ N * (μ Set.univ).toReal := by
    calc
      (∫ x in Fᶜ, f x ∂μ) = ∫ x, f x ∂μ.restrict Fᶜ := rfl
      _ ≤ ∫ x, N ∂μ.restrict Fᶜ := hLowInt
      _ ≤ N * (μ Set.univ).toReal := by
        have hmeasure : (μ Fᶜ).toReal ≤ (μ Set.univ).toReal :=
          ENNReal.toReal_mono (measure_ne_top μ Set.univ)
            (measure_mono (subset_univ Fᶜ))
        calc
          (∫ x, N ∂μ.restrict Fᶜ) = (μ Fᶜ).toReal * N := by
            simp [Measure.real, smul_eq_mul]
          _ = N * (μ Fᶜ).toReal := by ring
          _ ≤ N * (μ Set.univ).toReal := mul_le_mul_of_nonneg_left hmeasure hN0
  have hHighEq : (∫ x in F, f x ∂μ) = ∫ x in E, f x ∂μ := by
    calc
      (∫ x in F, f x ∂μ) = ∫ x, F.indicator f x ∂μ :=
        (integral_indicator₀ hF.nullMeasurableSet).symm
      _ = ∫ x, E.indicator f x ∂μ := integral_congr_ae (by
        filter_upwards [hEq] with x hx
        have hiff : x ∈ F ↔ x ∈ E := Iff.of_eq hx
        by_cases h : x ∈ F
        · have he := hiff.mp h
          simp [h, he]
        · have he : x ∉ E := fun he => h (hiff.mpr he)
          simp [h, he])
      _ = ∫ x in E, f x ∂μ := integral_indicator₀ hE
  have hsum : K ≤ (∫ x in E, f x ∂μ) + (∫ x in Fᶜ, f x ∂μ) := by
    calc
      K ≤ ∫ x, f x ∂μ := hMass
      _ = (∫ x in F, f x ∂μ) + (∫ x in Fᶜ, f x ∂μ) := (integral_add_compl hF hInt).symm
      _ = (∫ x in E, f x ∂μ) + (∫ x in Fᶜ, f x ∂μ) := by rw [hHighEq]
  rw [hN] at hLowSet
  linarith

private theorem hc_holder_superlevel_measure_lower
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (f : α → ℝ) (E F : Set α) (q c M : ℝ)
    (hq : 1 < q)
    (hE : NullMeasurableSet E μ) (hF : MeasurableSet F) (hEq : F =ᵐ[μ] E)
    (hf : MemLp (fun x => |f x|) (ENNReal.ofReal q) μ)
    (hnonneg : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hpow : (∫ x, |f x|^q ∂μ) ≤ M)
    (hMass : c ≤ ∫ x in E, f x ∂μ) :
    c ≤ M^(1/q) * (μ E).toReal^(1-1/q) := by
  let r : ℝ := 1/(1-1/q)
  let g : α → ℝ := F.indicator (fun _ => (1:ℝ))
  have hqpos : 0 < q := lt_trans zero_lt_one hq
  have hinvpos : 0 < 1/q := one_div_pos.mpr hqpos
  have hinvlt : 1/q < 1 := (div_lt_one hqpos).2 hq
  have hrpos : 0 < r := div_pos one_pos (sub_pos.mpr hinvlt)
  have hrInv : 1/r = 1-1/q := by
    dsimp [r]
    field_simp [ne_of_gt (sub_pos.mpr hinvlt)]
  have hconj : q.HolderConjugate r := by
    dsimp [r]
    simpa only [one_div, inv_inv] using
      (Real.HolderConjugate.inv_one_sub_inv hinvpos hinvlt)
  have hgsm : AEStronglyMeasurable g μ := (measurable_const.indicator hF).aestronglyMeasurable
  have hgbound : ∀ᵐ x ∂μ, ‖g x‖ ≤ 1 := ae_of_all _ (by
    intro x
    by_cases hx : x ∈ F <;> simp [g, hx])
  have hg : MemLp g (ENNReal.ofReal r) μ := MemLp.of_bound hgsm 1 hgbound
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) hconj
    (Filter.Eventually.of_forall (fun _ => abs_nonneg _))
    (ae_of_all _ (by intro x; by_cases hx : x ∈ F <;> simp [g, hx])) hf hg
  have hprodEq : (fun x => |f x| * g x) =ᵐ[μ] E.indicator f := by
    filter_upwards [hEq, hnonneg] with x hx hfx
    by_cases h : x ∈ F
    · have hE' : x ∈ E := hx.mp h
      simp [g, h, hE', abs_of_nonneg hfx]
    · have hE' : x ∉ E := by
        intro hE'
        exact h (hx.mpr hE')
      simp [g, h, hE']
  have hleft : (∫ x, |f x| * g x ∂μ) = ∫ x in E, f x ∂μ := by
    calc
      (∫ x, |f x| * g x ∂μ) = ∫ x, E.indicator f x ∂μ := integral_congr_ae hprodEq
      _ = ∫ x in E, f x ∂μ := integral_indicator₀ hE
  have hgp : (∫ x, g x^r ∂μ) = (μ E).toReal := by
    have hpowEq : (fun x => g x^r) =ᵐ[μ] g := by
      filter_upwards with x
      by_cases hx : x ∈ F <;> simp [g, hx, hrpos.ne']
    calc
      (∫ x, g x^r ∂μ) = ∫ x, g x ∂μ := integral_congr_ae hpowEq
      _ = ∫ x in F, (1:ℝ) ∂μ := integral_indicator₀ hF.nullMeasurableSet
      _ = (μ F).toReal := by simp [Measure.real]
      _ = (μ E).toReal := by rw [measure_congr hEq]
  have hpower : 0 ≤ ∫ x, |f x|^q ∂μ := integral_nonneg_of_ae (by
    filter_upwards with x
    exact Real.rpow_nonneg (abs_nonneg _) _)
  have hfirst : (∫ x, |f x|^q ∂μ)^(1/q) ≤ M^(1/q) :=
    Real.rpow_le_rpow hpower hpow (by positivity)
  have hholder' : (∫ x in E, f x ∂μ) ≤
      M^(1/q) * (μ E).toReal^(1-1/q) := by
    calc
      (∫ x in E, f x ∂μ) = ∫ x, |f x| * g x ∂μ := hleft.symm
      _ ≤ (∫ x, |f x|^q ∂μ)^(1/q) * (∫ x, g x^r ∂μ)^(1/r) := hholder
      _ = (∫ x, |f x|^q ∂μ)^(1/q) * (μ E).toReal^(1-1/q) := by rw [hgp, hrInv]
      _ ≤ M^(1/q) * (μ E).toReal^(1-1/q) := by
        exact mul_le_mul_of_nonneg_right hfirst
          (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  exact hMass.trans hholder'

private theorem hc_integral_superlevel_from_slices
    {X : Type*} [MeasurableSpace X] (μx : Measure X) [IsFiniteMeasure μx]
    (I : Set ℝ) (hIfin : volume I ≠ ∞) (u : X × ℝ → ℝ) (N c K : ℝ)
    (hK : 0 ≤ K)
    (hS : NullMeasurableSet {z | N < u z} (μx.prod (volume.restrict I)))
    (hu : AEStronglyMeasurable u (μx.prod (volume.restrict I)))
    (hubound : ∀ᵐ z ∂(μx.prod (volume.restrict I)), ‖u z‖ ≤ K)
    (hSliceNull : ∀ᵐ t ∂volume.restrict I,
      NullMeasurableSet {x | N < u (x,t)} μx)
    (hSlice : ∀ᵐ t ∂volume.restrict I,
      c ≤ ∫ x in {x | N < u (x,t)}, u (x,t) ∂μx) :
    c * (volume I).toReal ≤
      ∫ z in {z | N < u z}, u z ∂(μx.prod (volume.restrict I)) := by
  classical
  let μt := volume.restrict I
  let μ := μx.prod μt
  let : IsFiniteMeasure μt := isFiniteMeasure_restrict.mpr hIfin
  let : IsFiniteMeasure μ := by
    constructor
    change (μx.prod μt) (Set.univ : Set (X × ℝ)) < ∞
    rw [← Set.univ_prod_univ, Measure.prod_prod]
    exact ENNReal.mul_lt_top
      (IsFiniteMeasure.measure_univ_lt_top (μ := μx))
      (IsFiniteMeasure.measure_univ_lt_top (μ := μt))
  let S : Set (X × ℝ) := {z | N < u z}
  let F : Set (X × ℝ) := toMeasurable μ S
  have hF : MeasurableSet F := measurableSet_toMeasurable μ S
  have hEq : F =ᵐ[μ] S := NullMeasurableSet.toMeasurable_ae_eq hS
  have hEqSwap : ∀ᵐ z ∂(μt.prod μx), F (z.2,z.1) = S (z.2,z.1) := by
    simpa only [Prod.swap] using
      (Measure.measurePreserving_swap (μ := μt) (ν := μx)).quasiMeasurePreserving.ae hEq
  have hEqSections : ∀ᵐ t ∂μt, ∀ᵐ x ∂μx, F (x,t) = S (x,t) :=
    Measure.ae_ae_of_ae_prod hEqSwap
  have hfBound : ∀ᵐ z ∂μ, ‖F.indicator u z‖ ≤ K := by
    filter_upwards [hubound] with z hz
    change ‖if z ∈ F then u z else 0‖ ≤ K
    by_cases hzF : z ∈ F
    · simpa [hzF] using hz
    · simp [hzF, hK]
  have hfInt : Integrable (F.indicator u) μ :=
    (integrable_const K).mono' (hu.indicator hF) (by
      filter_upwards [hfBound] with z hz
      simpa [Real.norm_eq_abs, abs_of_nonneg hK] using hz)
  have hfOuter : Integrable (fun t => ∫ x, F.indicator u (x,t) ∂μx) μt :=
    hfInt.integral_prod_right
  have hinner : ∀ᵐ t ∂μt,
      ∫ x, F.indicator u (x,t) ∂μx =
        ∫ x in {x | N < u (x,t)}, u (x,t) ∂μx := by
    filter_upwards [hEqSections, hSliceNull] with t hsection hnull
    calc
      ∫ x, F.indicator u (x,t) ∂μx = ∫ x, S.indicator u (x,t) ∂μx :=
        integral_congr_ae (by
          filter_upwards [hsection] with x hx
          have hiff : (x,t) ∈ F ↔ (x,t) ∈ S := Iff.of_eq hx
          by_cases h : (x,t) ∈ F
          · have hs := hiff.mp h
            change (if (x,t) ∈ F then u (x,t) else 0) =
              (if (x,t) ∈ S then u (x,t) else 0)
            rw [if_pos h, if_pos hs]
          · have hs : (x,t) ∉ S := fun hs => h (hiff.mpr hs)
            change (if (x,t) ∈ F then u (x,t) else 0) =
              (if (x,t) ∈ S then u (x,t) else 0)
            rw [if_neg h, if_neg hs])
      _ = ∫ x, {x | N < u (x,t)}.indicator (fun y => u (y,t)) x ∂μx :=
        integral_congr_ae (ae_of_all _ (fun x => rfl))
      _ = ∫ x in {x | N < u (x,t)}, u (x,t) ∂μx := integral_indicator₀ hnull
  have houterLower : ∀ᵐ t ∂μt, c ≤ ∫ x, F.indicator u (x,t) ∂μx := by
    filter_upwards [hinner, hSlice] with t hinner ht
    rw [hinner]
    exact ht
  calc
    c * (volume I).toReal = ∫ t, c ∂μt := by
      calc
        c * (volume I).toReal = (volume I).toReal * c := by ring
        _ = ∫ t, c ∂μt := by simp [μt, Measure.real, smul_eq_mul]
    _ ≤ ∫ t, ∫ x, F.indicator u (x,t) ∂μx ∂μt :=
      integral_mono_ae (integrable_const c) hfOuter houterLower
    _ = ∫ z, F.indicator u z ∂μ := (integral_prod_symm _ hfInt).symm
    _ = ∫ z in S, u z ∂μ := by
      calc
        ∫ z, F.indicator u z ∂μ = ∫ z, S.indicator u z ∂μ :=
          integral_congr_ae (by
            filter_upwards [hEq] with z hz
            have hiff : F z ↔ S z := Iff.of_eq hz
            by_cases h : z ∈ F
            · have hs := hiff.mp h
              change z ∈ S at hs
              change (if z ∈ F then u z else 0) = (if z ∈ S then u z else 0)
              rw [if_pos h, if_pos hs]
            · have hs : z ∉ S := fun hs => h (hiff.mpr hs)
              change ¬ (z ∈ S) at hs
              change (if z ∈ F then u z else 0) = (if z ∈ S then u z else 0)
              rw [if_neg h, if_neg hs])
        _ = ∫ z in S, u z ∂μ := integral_indicator₀ hS

private theorem hc_restrict_superlevel_integral
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (B E : Set α)
    (f : α → ℝ) (hB : MeasurableSet B)
    (hE : NullMeasurableSet E (μ.restrict B))
    (hBE : NullMeasurableSet (B ∩ E) μ) :
    (∫ x in E, f x ∂(μ.restrict B)) = ∫ x in B ∩ E, f x ∂μ := by
  classical
  calc
    (∫ x in E, f x ∂(μ.restrict B)) = ∫ x, E.indicator f x ∂(μ.restrict B) :=
      (integral_indicator₀ hE).symm
    _ = ∫ x in B, E.indicator f x ∂μ := rfl
    _ = ∫ x, B.indicator (E.indicator f) x ∂μ :=
      (integral_indicator₀ hB.nullMeasurableSet).symm
    _ = ∫ x, (B ∩ E).indicator f x ∂μ := integral_congr_ae (ae_of_all _ (by
      intro x
      by_cases hxB : x ∈ B
      · by_cases hxE : x ∈ E
        · simp [Set.indicator_of_mem, hxB, hxE]
        · simp [Set.indicator, hxB, hxE]
      · simp [Set.indicator, hxB]))
    _ = ∫ x in B ∩ E, f x ∂μ := integral_indicator₀ hBE

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_cold_mass_and_slice_constants (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (sigma : ℝ) (hsigma : 0 < sigma) :
    ∃ C0 N0 delta0 : ℝ, 0 < C0 ∧ 0 < N0 ∧ 0 < delta0 ∧ delta0 < 1 ∧
      N0 = C0/(2*(volume (PParabolic.euclideanBall (n := n) (5/4))).toReal) ∧
      ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p 0 ((2 : ℝ)^p.val) u G →
      coldTail p.val sigma u →
      2*C0 ≤ (∫ x in PParabolic.euclideanBall (n := n) 1, u (x,0)) →
      (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
        C0 ≤ (∫ x in PParabolic.euclideanBall (n := n) (5/4), u (x,t))) ∧
      ∃ tstar ∈ Ioo (0 : ℝ) 1, PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u tstar ∧
        PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.euclideanBall (n := n) (5/4)) u tstar 1 ∧
        PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.euclideanBall (n := n) (5/4)) u tstar (-1) ∧
        ENNReal.ofReal delta0 * volume (PParabolic.euclideanBall (n := n) (5/4)) ≤
          volume {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall (5/4) ∧ N0 < u (x,tstar)} := by
  classical
  dsimp only
  let q : ℝ := p.val - 1 + p.val / (2 * n)
  let B : Set (PParabolic.Space n) := PParabolic.euclideanBall (n := n) (5/4)
  let I : Set ℝ := Ioo (0 : ℝ) 1
  let Bbig : Set (PParabolic.Space n) := PParabolic.euclideanBall (n := n) (3/2)
  let Ibig : Set ℝ := Ioo (0 : ℝ) 2
  have hnR : (0 : ℝ) < n := by
    exact_mod_cast (Nat.lt_of_lt_of_le (by decide : 0 < 2) hn)
  have hqlo : p.val - 2 < q := by
    dsimp [q]
    have hfrac : 0 < p.val / (2 * n) := div_pos p.pos (by positivity)
    linarith
  have hq : 1 < q := by
    dsimp [q]
    have hfrac : 0 < p.val / (2 * n) := div_pos p.pos (by positivity)
    linarith
  have hfrac : p.val / (2 * n) < p.val / n :=
    div_lt_div_of_pos_left p.pos hnR (by nlinarith)
  have hqhi : q < p.val - 1 + p.val / n := by
    dsimp [q]
    linarith
  obtain ⟨C0, hC0, hMass⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_cold_mass_constant n hn p hp sigma hsigma
  obtain ⟨Cm, hCm, hMoments⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_cold_moment_constant n hn p hp sigma hsigma q hqlo hqhi
  have hC : 0 < Cm^(1/q) := Real.rpow_pos_of_pos hCm _
  have hBmeas : MeasurableSet B := (PParabolic.Analysis.isOpen_euclideanBall (n := n) (5/4)).measurableSet
  have hBpos : 0 < (volume : Measure (PParabolic.Space n)) B := by
    apply (PParabolic.Analysis.isOpen_euclideanBall (n := n) (5/4)).measure_pos volume
    refine ⟨0, ?_⟩
    change PParabolic.spatialLength (0 : PParabolic.Space n) < 5/4
    simp [PParabolic.Analysis.spatialLength_eq_norm]
  have hBfin : (volume : Measure (PParabolic.Space n)) B ≠ ∞ :=
    (PParabolic.Analysis.isBounded_euclideanBall (n := n) (5/4)).measure_lt_top.ne
  have hVpos : 0 < ((volume : Measure (PParabolic.Space n)) B).toReal :=
    ENNReal.toReal_pos hBpos.ne' hBfin
  let N0 : ℝ := C0 / (2 * ((volume : Measure (PParabolic.Space n)) B).toReal)
  have hN0 : 0 < N0 := div_pos hC0 (mul_pos (by norm_num) hVpos)
  have hN0eq : N0 = C0 / (2 * ((volume : Measure (PParabolic.Space n)) B).toReal) := rfl
  let μx : Measure (PParabolic.Space n) := volume.restrict B
  have hμxfin : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hBfin
  have hBbigfin : volume Bbig ≠ ∞ :=
    (PParabolic.Analysis.isBounded_euclideanBall (n := n) (3/2)).measure_lt_top.ne
  have hI : MeasurableSet I := measurableSet_Ioo
  have hIfin : volume I ≠ ∞ := (Metric.isBounded_Ioo _ _).measure_lt_top.ne
  have hIreal : (volume I).toReal = 1 := by simp [I, Real.volume_Ioo]
  have hpow1 : 1 < (2 : ℝ)^p.val := Real.one_lt_rpow (by norm_num) (by linarith only [hp])
  have hpow2 : 2 < (2 : ℝ)^p.val := by
    have hpow : (2 : ℝ)^(2 : ℝ) < (2 : ℝ)^p.val :=
      Real.rpow_lt_rpow_of_exponent_lt (x := (2 : ℝ)) (y := (2 : ℝ)) (z := p.val)
        (by norm_num) hp
    have hpow4 : (4 : ℝ) < (2 : ℝ)^p.val := by
      calc
        4 = (2 : ℝ)^(2 : ℝ) := by norm_num
        _ < (2 : ℝ)^p.val := hpow
    linarith
  let U : Set (PParabolic.Space n × ℝ) :=
      {x : PParabolic.Space n | PParabolic.spatialLength x < 8} ×ˢ Ioo 0 ((2 : ℝ)^p.val)
  have hroom : B ×ˢ I ⊆ U := by
    intro z hz
    change PParabolic.spatialLength z.1 < 8 ∧ z.2 ∈ Ioo 0 ((2 : ℝ)^p.val)
    rcases hz with ⟨hzB, hzT⟩
    have hzB' : PParabolic.spatialLength z.1 < 5/4 := by simpa [B, PParabolic.euclideanBall] using hzB
    exact ⟨by linarith, ⟨hzT.1, lt_trans hzT.2 hpow1⟩⟩
  have hBigSubU : Bbig ×ˢ Ibig ⊆ U := by
    intro z hz
    change PParabolic.spatialLength z.1 < 8 ∧ z.2 ∈ Ioo 0 ((2 : ℝ)^p.val)
    rcases hz with ⟨hzB, hzT⟩
    have hzB' : PParabolic.spatialLength z.1 < 3/2 := by simpa [Bbig, PParabolic.euclideanBall] using hzB
    exact ⟨by linarith, ⟨hzT.1, lt_trans hzT.2 hpow2⟩⟩
  let μt : Measure ℝ := volume.restrict I
  let μ : Measure (PParabolic.Space n × ℝ) := μx.prod μt
  have hμeq : μ = volume.restrict (B ×ˢ I) := by
    dsimp [μ, μx, μt]
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hμle : μ ≤ volume.restrict U := by
    rw [hμeq]
    exact Measure.restrict_mono hroom le_rfl
  have hμbigle : μ ≤ volume.restrict (Bbig ×ˢ Ibig) := by
    have hsubset : B ×ˢ I ⊆ Bbig ×ˢ Ibig := by
      apply Set.prod_mono
      · intro x hx
        have hx' : PParabolic.spatialLength x < 5/4 := by simpa [B, PParabolic.euclideanBall] using hx
        change PParabolic.spatialLength x < 3/2
        linarith
      · intro t ht
        exact ⟨ht.1, lt_trans ht.2 (by norm_num)⟩
    rw [hμeq]
    exact Measure.restrict_mono hsubset le_rfl
  have hCylmeas : MeasurableSet (B ×ˢ I) := hBmeas.prod hI
  have hCylvol : volume (B ×ˢ I) = volume B * volume I := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
  have hCylfin : volume (B ×ˢ I) ≠ ∞ := by
    rw [hCylvol]
    exact ENNReal.mul_ne_top hBfin hIfin
  have hCylpos : 0 < volume (B ×ˢ I) := by
    rw [hCylvol]
    have hIpos : 0 < volume I := by
      rw [Real.volume_Ioo]
      norm_num [I]
    exact ENNReal.mul_pos hBpos.ne' hIpos.ne'
  have hVcpos : 0 < (volume (B ×ˢ I)).toReal :=
    ENNReal.toReal_pos hCylpos.ne' hCylfin
  let a : ℝ := 1 - 1/q
  have ha : 0 < a := by
    dsimp [a]
    have hqpos : 0 < q := lt_trans zero_lt_one hq
    have hrecip : 1/q < 1 := (div_lt_one hqpos).2 hq
    linarith
  let rho : ℝ := ((C0/2) / (Cm^(1/q)))^(1/a)
  have hrho : 0 < rho := Real.rpow_pos_of_pos (div_pos (by linarith) hC) _
  let delta0 : ℝ := min (1/2) (rho / (2 * (volume (B ×ˢ I)).toReal))
  have hdelta : 0 < delta0 := lt_min (by norm_num) (div_pos hrho (mul_pos (by norm_num) hVcpos))
  have hdelta1 : delta0 < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hdeltaVol : delta0 * (volume (B ×ˢ I)).toReal < rho := by
    have hsmall : delta0 * (volume (B ×ˢ I)).toReal ≤ rho/2 := by
      calc
        delta0 * (volume (B ×ˢ I)).toReal ≤
            (rho / (2 * (volume (B ×ˢ I)).toReal)) * (volume (B ×ˢ I)).toReal :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hVcpos.le
        _ = rho/2 := by field_simp [ne_of_gt hVcpos]
    linarith
  refine ⟨C0, N0, delta0, hC0, hN0, hdelta, hdelta1, hN0eq, ?_⟩
  intro u G hu htail hseed
  have hmassAE := hMass u G hu htail hseed
  have hmoment := hMoments u G hu htail
  have hlevel : NullMeasurableSet {z : PParabolic.Space n × ℝ | N0 < u z} (volume.restrict U) :=
    nullMeasurableSet_lt aemeasurable_const hu.1.1.1.aemeasurable
  have hroom8 : PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 8 ×ˢ I ⊆ U := by
    intro z hz
    change PParabolic.spatialLength z.1 < 8 ∧ z.2 ∈ Ioo 0 ((2 : ℝ)^p.val)
    exact ⟨by simpa [PParabolic.Regularity.LocalEnergy.Hot.spatialBall, sub_zero] using hz.1,
      ⟨hz.2.1, lt_trans hz.2.2 hpow1⟩⟩
  have hLeb : ∀ᵐ t ∂volume.restrict I, PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u t :=
    PParabolic.Regularity.Internal.LocalEnergy.Hot.raw_ae_isLebesgueTime p hu.1.1 hroom8
  have hS : NullMeasurableSet {z : PParabolic.Space n × ℝ | N0 < u z} μ := hlevel.mono hμle
  have hSliceMass : ∀ᵐ t ∂μt,
      C0/2 ≤ ∫ x in {x : PParabolic.Space n | x ∈ B ∧ N0 < u (x,t)}, u (x,t) := by
    filter_upwards [hmassAE, hLeb] with t hmass ht
    have huSlice : AEMeasurable (fun x : PParabolic.Space n => u (x,t)) μx := by
      simpa only [μx, PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq] using
        (ht (5/4) (by norm_num) (by norm_num)).1.aemeasurable
    let Et : Set (PParabolic.Space n) := {x | N0 < u (x,t)}
    have hEt : NullMeasurableSet Et μx := by
      exact nullMeasurableSet_lt aemeasurable_const huSlice
    have hInt : Integrable (fun x : PParabolic.Space n => u (x,t)) μx := by
      change IntegrableOn (fun x : PParabolic.Space n => u (x,t)) (PParabolic.euclideanBall (n := n) (5/4)) volume
      exact hmass.1
    have hmassx : C0 ≤ ∫ x, u (x,t) ∂μx := by
      simpa [μx] using hmass.2
    have hNmass : N0 * (μx Set.univ).toReal = C0/2 := by
      have hμxuniv : μx Set.univ = volume B := by simp [μx]
      rw [hμxuniv, hN0eq]
      field_simp [ne_of_gt hVpos]
    have hcut := Wiener.LocalEnergy.Degenerate.hc_superlevel_mass_lower μx (fun x => u (x,t)) Et C0 N0 hEt
      hInt hmassx hNmass hN0.le
      (ae_of_all _ (fun x hx => le_of_not_gt hx))
    have hEtFull : NullMeasurableSet (B ∩ Et) (volume : Measure (PParabolic.Space n)) := by
      apply (nullMeasurableSet_restrict_of_subset (show B ∩ Et ⊆ B from fun _ hx => hx.1)).mp
      exact hBmeas.nullMeasurableSet.inter hEt
    have hconverted := Wiener.LocalEnergy.Degenerate.hc_restrict_superlevel_integral (volume : Measure (PParabolic.Space n)) B Et
      (fun x => u (x,t)) hBmeas hEt hEtFull
    have hcut' : C0/2 ≤ ∫ x in Et, u (x,t) ∂(volume.restrict B) := by
      simpa [μx] using hcut
    have hsets : B ∩ Et = {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall (5/4) ∧ N0 < u (x,t)} := by
      ext x
      simp [B, Et]
    have hconverted' : (∫ x in Et, u (x,t) ∂(volume.restrict B)) =
        ∫ x in {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall (5/4) ∧ N0 < u (x,t)}, u (x,t) := by
      rw [hconverted, hsets]
    exact hcut'.trans_eq hconverted'
  have hSliceMassRestr : ∀ᵐ t ∂μt,
      C0/2 ≤ ∫ x in {x : PParabolic.Space n | N0 < u (x,t)}, u (x,t) ∂μx := by
    filter_upwards [hSliceMass, hLeb] with t hm ht
    let Et : Set (PParabolic.Space n) := {x | N0 < u (x,t)}
    have huSlice : AEMeasurable (fun x : PParabolic.Space n => u (x,t)) μx := by
      simpa only [μx, PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq] using
        (ht (5/4) (by norm_num) (by norm_num)).1.aemeasurable
    have hEt : NullMeasurableSet Et μx := nullMeasurableSet_lt aemeasurable_const huSlice
    have hEtFull : NullMeasurableSet (B ∩ Et) (volume : Measure (PParabolic.Space n)) := by
      apply (nullMeasurableSet_restrict_of_subset (show B ∩ Et ⊆ B from fun _ hx => hx.1)).mp
      exact hBmeas.nullMeasurableSet.inter hEt
    have hconverted := Wiener.LocalEnergy.Degenerate.hc_restrict_superlevel_integral (volume : Measure (PParabolic.Space n)) B Et
      (fun x => u (x,t)) hBmeas hEt hEtFull
    have hsets : B ∩ Et = {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall (5/4) ∧ N0 < u (x,t)} := by
      ext x
      simp [B, Et]
    have hm' : C0/2 ≤ ∫ x in B ∩ Et, u (x,t) := by simpa [hsets] using hm
    calc
      C0/2 ≤ ∫ x in B ∩ Et, u (x,t) := hm'
      _ = ∫ x in Et, u (x,t) ∂(volume.restrict B) := hconverted.symm
  refine ⟨?_, ?_⟩
  · filter_upwards [hmassAE] with t ht
    exact ht.2
  ·
    let S : Set (PParabolic.Space n × ℝ) := {z | N0 < u z}
    let E : Set (PParabolic.Space n × ℝ) := {z | z ∈ B ×ˢ I ∧ N0 < u z}
    have hS' : NullMeasurableSet S μ := by simpa [S] using hS
    have hEsubU : E ⊆ U := by
      intro z hz
      exact hroom hz.1
    have hEfull : NullMeasurableSet E (volume : Measure (PParabolic.Space n × ℝ)) := by
      apply (nullMeasurableSet_restrict_of_subset hEsubU).mp
      exact hCylmeas.nullMeasurableSet.inter hlevel
    have hμfin : IsFiniteMeasure μ := by
      rw [hμeq]
      exact isFiniteMeasure_restrict.mpr hCylfin
    let : IsFiniteMeasure μ := hμfin
    have hmeasure : μ S = (volume : Measure (PParabolic.Space n × ℝ)) E := by
      rw [hμeq, Measure.restrict_apply₀' hCylmeas.nullMeasurableSet]
      congr 1
      ext z
      simp [S, E, Set.mem_inter_iff, Set.mem_ofPred_eq, and_comm]
    have hEfin : (volume : Measure (PParabolic.Space n × ℝ)) E ≠ ∞ := by
      apply ne_top_of_le_ne_top hCylfin
      exact measure_mono (by intro z hz; exact hz.1)
    have hEμfin : μ S ≠ ∞ := measure_ne_top μ S
    obtain ⟨M, hboundU⟩ := hu.2.1
    have hboundμ : ∀ᵐ z ∂μ, 0 ≤ u z ∧ u z ≤ M := by
      filter_upwards [hboundU.filter_mono (ae_mono hμle)] with z hz
      exact hz
    have hK : 0 ≤ max M 0 := le_max_right _ _
    have hboundNorm : ∀ᵐ z ∂μ, ‖u z‖ ≤ max M 0 := by
      filter_upwards [hboundμ] with z hz
      rw [Real.norm_eq_abs, abs_of_nonneg hz.1]
      exact le_trans hz.2 (le_max_left _ _)
    have huμ : AEStronglyMeasurable u μ :=
      (hu.1.1.1.aemeasurable.mono_measure hμle).aestronglyMeasurable
    have hGlobalMass := Wiener.LocalEnergy.Degenerate.hc_integral_superlevel_from_slices μx I hIfin u N0 (C0/2)
      (max M 0) hK hS' huμ hboundNorm
      (by
        filter_upwards [hLeb] with t ht
        exact nullMeasurableSet_lt aemeasurable_const (by
          simpa only [μx, PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq] using
            (ht (5/4) (by norm_num) (by norm_num)).1.aemeasurable))
      hSliceMassRestr
    have hMassE : C0/2 ≤ ∫ z in S, u z ∂μ := by
      simpa [hIreal] using hGlobalMass
    let F : Set (PParabolic.Space n × ℝ) := toMeasurable μ S
    have hF : MeasurableSet F := measurableSet_toMeasurable μ S
    have hEq : F =ᵐ[μ] S := NullMeasurableSet.toMeasurable_ae_eq hS'
    have hqpos : 0 < q := lt_trans zero_lt_one hq
    have hLp : MemLp u (ENNReal.ofReal q) μ := MemLp.of_bound huμ (max M 0) hboundNorm
    have hnonneg : ∀ᵐ z ∂μ, 0 ≤ u z := by
      filter_upwards [hboundμ] with z hz
      exact hz.1
    have hqenn0 : ENNReal.ofReal q ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hqpos
    have hqenntop : ENNReal.ofReal q ≠ ∞ := ENNReal.ofReal_ne_top
    have hUqInt : Integrable (fun z => |u z|^q) μ := by
      simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hqpos.le] using
        hLp.integrable_norm_rpow hqenn0 hqenntop
    let ν : Measure (PParabolic.Space n × ℝ) := volume.restrict (Bbig ×ˢ Ibig)
    have hMomentIntBig : Integrable (fun z => (u z + 1)^q) ν := by
      change IntegrableOn (fun z => (u z + 1)^q) (Bbig ×ˢ Ibig) volume
      exact hmoment.1
    have hMomentInt : Integrable (fun z => (u z + 1)^q) μ :=
      hMomentIntBig.mono_measure hμbigle
    have hboundBig : ∀ᵐ z ∂ν, 0 ≤ u z ∧ u z ≤ M := by
      have hνle : ν ≤ volume.restrict U := Measure.restrict_mono hBigSubU le_rfl
      filter_upwards [hboundU.filter_mono (ae_mono hνle)] with z hz
      exact hz
    have hMomentNonneg : ∀ᵐ z ∂ν, 0 ≤ (u z + 1)^q := by
      filter_upwards [hboundBig] with z hz
      exact Real.rpow_nonneg (by linarith [hz.1]) _
    have hpowAE : (fun z => |u z|^q) ≤ᵐ[μ] fun z => (u z+1)^q := by
      filter_upwards [hboundμ] with z hz
      rw [abs_of_nonneg hz.1]
      exact Real.rpow_le_rpow hz.1 (by linarith) hqpos.le
    have hMomentBound : ∫ z, (u z+1)^q ∂μ ≤ Cm := by
      calc
        ∫ z, (u z+1)^q ∂μ ≤ ∫ z, (u z+1)^q ∂ν :=
          integral_mono_measure hμbigle hMomentNonneg hMomentIntBig
        _ ≤ Cm := by simpa [Bbig, Ibig] using hmoment.2
    have hpow : ∫ z, |u z|^q ∂μ ≤ Cm := by
      calc
        ∫ z, |u z|^q ∂μ ≤ ∫ z, (u z+1)^q ∂μ := integral_mono_ae hUqInt hMomentInt hpowAE
        _ ≤ Cm := hMomentBound
    have hLpAbs : MemLp (fun z => |u z|) (ENNReal.ofReal q) μ := hLp.abs
    have hholder := Wiener.LocalEnergy.Degenerate.hc_holder_superlevel_measure_lower μ u S F q (C0/2) Cm hq
      hS' hF hEq hLpAbs hnonneg hpow hMassE
    have hHolderE : C0/2 ≤ Cm^(1/q) * ((volume : Measure (PParabolic.Space n × ℝ)) E).toReal^a := by
      simpa [hmeasure, a] using hholder
    have hdiv : (C0/2)/(Cm^(1/q)) ≤ ((volume : Measure (PParabolic.Space n × ℝ)) E).toReal^a := by
      rw [div_le_iff₀ hC]
      nlinarith [hHolderE]
    have hrpow : rho ≤ ((volume : Measure (PParabolic.Space n × ℝ)) E).toReal := by
      have hbase : 0 ≤ (C0/2)/(Cm^(1/q)) := by positivity
      have hroot := Real.rpow_le_rpow hbase hdiv (one_div_nonneg.mpr ha.le)
      have hexp : a * (1/a) = 1 := by field_simp [ne_of_gt ha]
      calc
        rho ≤ (((volume : Measure (PParabolic.Space n × ℝ)) E).toReal^a)^(1/a) := by
          simpa [rho] using hroot
        _ = ((volume : Measure (PParabolic.Space n × ℝ)) E).toReal^(a*(1/a)) :=
          (Real.rpow_mul ENNReal.toReal_nonneg a (1/a)).symm
        _ = ((volume : Measure (PParabolic.Space n × ℝ)) E).toReal := by rw [hexp, Real.rpow_one]
    have hdensReal : delta0 * (volume (B ×ˢ I)).toReal < ((volume : Measure (PParabolic.Space n × ℝ)) E).toReal :=
      lt_of_lt_of_le hdeltaVol hrpow
    have hdens : ENNReal.ofReal delta0 * volume (B ×ˢ I) <
        (volume : Measure (PParabolic.Space n × ℝ)) E := by
      apply (ENNReal.toReal_lt_toReal
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hCylfin) hEfin).mp
      simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hdelta.le] using hdensReal
    have haux :
        (C0/2 ≤ Cm^(1/q) * ((volume : Measure (PParabolic.Space n × ℝ)) E).toReal^a) ∧
        (ENNReal.ofReal delta0 * volume (B ×ˢ I) ≤
          (volume : Measure (PParabolic.Space n × ℝ)) E) ∧
        (∃ tstar ∈ Ioo (0 : ℝ) 1, PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u tstar ∧
          PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.euclideanBall (n := n) (5/4)) u tstar 1 ∧
          PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.euclideanBall (n := n) (5/4)) u tstar (-1) ∧
          ENNReal.ofReal delta0 * volume (PParabolic.euclideanBall (n := n) (5/4)) ≤
            volume {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall (5/4) ∧ N0 < u (x,tstar)}) := by
      refine ⟨hHolderE, ?_, ?_⟩
      · exact hdens.le
      ·
        have hSprod : NullMeasurableSet E
            ((volume : Measure (PParabolic.Space n)).prod (volume : Measure ℝ)) := by
          simpa only [← Measure.volume_eq_prod] using hEfull
        have hsub : E ⊆ B ×ˢ (Set.univ : Set ℝ) := by
          intro z hz
          exact ⟨hz.1.1, mem_univ _⟩
        let m : ℝ → ℝ := fun t => (volume {x : PParabolic.Space n | (x,t) ∈ E}).toReal
        obtain ⟨_hmsm, hmInt, hmMass⟩ := PParabolic.Regularity.Internal.LocalEnergy.Hot.finite_slice_mass_real_fubini volume E hSprod
          B hBfin hsub I hI hIfin
        have hEsubI : E ⊆ (Set.univ : Set (PParabolic.Space n)) ×ˢ I := by
          intro z hz
          exact ⟨mem_univ _, hz.1.2⟩
        have hsetEI : E ∩ ((Set.univ : Set (PParabolic.Space n)) ×ˢ I) = E := Set.inter_eq_left.mpr hEsubI
        have hmMass' : ∫ t in I, m t = (volume E).toReal := by
          rw [hmMass, hsetEI, ← Measure.volume_eq_prod]
        have hdenr :
            delta0 * (volume B).toReal * (volume I).toReal < ∫ t in I, m t := by
          have hdenr' := (ENNReal.toReal_lt_toReal
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hCylfin) hEfin).mpr hdens
          rw [hCylvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal hdelta.le] at hdenr'
          simpa [hmMass', mul_assoc] using hdenr'
        have hzero : ∀ t ∉ (Set.univ : Set ℝ), m t = 0 := by
          intro t ht
          exact (ht (mem_univ t)).elim
        have hgood : ∀ᵐ t ∂volume.restrict I, t ∈ (Set.univ : Set ℝ) → PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u t := by
          filter_upwards [hLeb] with t ht _
          exact ht
        have hpos := PParabolic.Regularity.Internal.LocalEnergy.Hot.positive_measure_good_strict_density hI hIfin m
          (delta0 * (volume B).toReal)
          (mul_nonneg hdelta.le ENNReal.toReal_nonneg) (PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u)
          hmInt hzero hgood hdenr
        obtain ⟨tstar, htstar⟩ := nonempty_of_measure_ne_zero hpos.ne'
        have htI : tstar ∈ I := by
          change 0 < tstar ∧ tstar < 1
          exact ⟨htstar.1.1.1, htstar.1.1.2⟩
        have hgoodstar : PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u tstar := htstar.2.1
        have hmeasurestar : delta0 * (volume B).toReal < m tstar := htstar.2.2
        have hmstar : m tstar =
            (volume {x : PParabolic.Space n | x ∈ B ∧ N0 < u (x,tstar)}).toReal := by
          simp [m, E, htI, Set.mem_prod]
        have hsliceFin : volume {x : PParabolic.Space n | x ∈ B ∧ N0 < u (x,tstar)} ≠ ∞ := by
          apply ne_top_of_le_ne_top hBfin
          exact measure_mono (by intro x hx; exact hx.1)
        have hsliceStrict : ENNReal.ofReal delta0 * volume B <
            volume {x : PParabolic.Space n | x ∈ B ∧ N0 < u (x,tstar)} := by
          apply (ENNReal.toReal_lt_toReal
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBfin) hsliceFin).mp
          simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hdelta.le, hmstar] using hmeasurestar
        have hright : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.euclideanBall (n := n) (5/4)) u tstar 1 := by
          simpa only [PParabolic.FunctionSpaces.quantitativePhysicalBall, sub_zero, PParabolic.euclideanBall] using
            (PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace.Internal.right_lebesgue_slice (hu := hu) (5/4) tstar (by norm_num) (by norm_num)
              ⟨htI.1.le, lt_trans htI.2 hpow1⟩)
        have hleft : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.euclideanBall (n := n) (5/4)) u tstar (-1) := by
          simpa only [PParabolic.FunctionSpaces.quantitativePhysicalBall, sub_zero, PParabolic.euclideanBall] using
          (PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace.Internal.left_lebesgue_slice (hu := hu) (5/4) tstar (by norm_num) (by norm_num)
            ⟨htI.1, lt_trans htI.2 hpow1⟩)
        refine ⟨tstar, ?_, hgoodstar, hright, hleft, hsliceStrict.le⟩
        simpa [I] using htI
    exact haux.2.2


end Wiener.LocalEnergy.Degenerate
