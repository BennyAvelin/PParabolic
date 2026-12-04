/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Analysis.SmoothApproximation.TimeConvolutionL1
public import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialTimeSection
public import PParabolic.Capacity.Capacity.CompactReductionRiesz
import PParabolic.Capacity.Infrastructure.Necessity.FiniteCubeUnionTerminalMass
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory
namespace Wiener.Necessity

/-- A symmetric integrable unit-mass time kernel has exactly half its mass
on each side of the origin. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.symmetric_time_kernel_half_mass (κ : ℝ → ℝ) (hκ : Integrable κ volume)
    (hsym : ∀ t, κ (-t) = κ t) (hmass : ∫ t, κ t = 1) :
    (∫ t in Iio 0, κ t) = 1 / 2 ∧ (∫ t in Ici 0, κ t) = 1 / 2 := by
  have hz : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by
    rw [ae_iff]
    simpa only [not_ne_iff, ofPred_eq_eq_singleton] using (measure_singleton (0 : ℝ) : (volume : Measure ℝ) {(0 : ℝ)} = 0)
  have heq : (fun t : ℝ => (Iio (0 : ℝ)).indicator κ (-t)) =ᵐ[volume]
      (Ici (0 : ℝ)).indicator κ := by
    filter_upwards [hz] with t ht
    by_cases h : 0 < t
    · have hlt : -t ∈ Iio (0 : ℝ) := by
        change -t < 0
        linarith
      have hge : t ∈ Ici (0 : ℝ) := h.le
      rw [indicator_of_mem hlt, indicator_of_mem hge, hsym]
    · have htneg : t < 0 := lt_of_le_of_ne (le_of_not_gt h) ht
      have hnlt : -t ∉ Iio (0 : ℝ) := by simp only [mem_Iio, not_lt]; linarith
      have hnge : t ∉ Ici (0 : ℝ) := by simp only [mem_Ici, not_le]; exact htneg
      rw [indicator_of_notMem hnlt, indicator_of_notMem hnge]
  have hneg := integral_neg_eq_self ((Iio (0 : ℝ)).indicator κ) volume
  have hequal : (∫ t in Ici 0, κ t) = ∫ t in Iio 0, κ t := by
    calc
      _ = ∫ t, (Ici (0 : ℝ)).indicator κ t := (integral_indicator measurableSet_Ici).symm
      _ = ∫ t, (Iio (0 : ℝ)).indicator κ (-t) := (integral_congr_ae heq).symm
      _ = ∫ t, (Iio (0 : ℝ)).indicator κ t := hneg
      _ = _ := integral_indicator measurableSet_Iio
  have hsum := integral_add_compl (s := Iio (0 : ℝ)) measurableSet_Iio hκ
  simp only [compl_Iio, hmass] at hsum
  constructor <;> linarith


/-- One symmetric time convolution retains half a nonnegative contact level. -/
private theorem symmetric_time_convolution_lower (κ f : ℝ → ℝ)
    (hκc : Continuous κ) (hκs : HasCompactSupport κ) (hκnonneg : ∀ u, 0 ≤ κ u)
    (hsym : ∀ u, κ (-u) = κ u) (hmass : ∫ u, κ u = 1)
    (h : ℝ) (_hh : 0 < h) (hks : Function.support κ ⊆ Ioo (-h) h)
    (s T A B : ℝ) (_hA : 0 ≤ A) (_hB : 0 ≤ B)
    (hf : Measurable f) (hfb : ∀ t, 0 ≤ f t ∧ f t ≤ B)
    (hcontact : ∀ t, s < t → t ≤ T → A ≤ f t) :
    let V : ℝ → ℝ := fun t => ∫ u, κ u * f (t-u)
    Measurable V ∧ (∀ t, 0 ≤ V t ∧ V t ≤ B) ∧
      ∀ t, s ≤ t → t ≤ T-h → A/2 ≤ V t := by
  classical
  dsimp only
  have hκ : Integrable κ volume := hκc.integrable_of_hasCompactSupport hκs
  have hhalf := (PParabolic.Capacity.Internal.Necessity.symmetric_time_kernel_half_mass κ hκ hsym hmass).1
  let V : ℝ → ℝ := fun t => ∫ u, κ u * f (t-u)
  have hprod : Measurable (fun z : ℝ × ℝ => κ z.2 * f (z.1-z.2)) :=
    (hκc.measurable.comp measurable_snd).mul (hf.comp (measurable_fst.sub measurable_snd))
  have hVm : Measurable V := hprod.stronglyMeasurable.integral_prod_right.measurable
  have hint (t : ℝ) : Integrable (fun u => κ u * f (t-u)) volume := by
    have hfbound : ∀ᵐ u : ℝ ∂volume, ‖f (t-u)‖ ≤ B :=
      Filter.Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hfb _).1]
        exact (hfb _).2
    have hfmeas : AEStronglyMeasurable (fun u => f (t-u)) volume :=
      (hf.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    simpa only [mul_comm] using hκ.bdd_mul hfmeas hfbound
  have hVbounds (t : ℝ) : 0 ≤ V t ∧ V t ≤ B := by
    constructor
    · exact integral_nonneg fun u => mul_nonneg (hκnonneg u) (hfb _).1
    · calc
        V t ≤ ∫ u, κ u * B := integral_mono (hint t) (hκ.mul_const B)
          (fun u => mul_le_mul_of_nonneg_left (hfb _).2 (hκnonneg u))
        _ = B := by rw [integral_mul_const, hmass, one_mul]
  refine ⟨hVm,hVbounds,?_⟩
  intro t hst htT
  let lower : ℝ → ℝ := (Iio (0 : ℝ)).indicator (fun u => A * κ u)
  have hilower : Integrable lower volume := (hκ.const_mul A).indicator measurableSet_Iio
  have hle : ∀ u, lower u ≤ κ u * f (t-u) := by
    intro u
    by_cases hu : u < 0
    · have hu' : u ∈ Iio (0 : ℝ) := hu
      rw [show lower u = A * κ u from indicator_of_mem hu' (fun u => A * κ u)]
      by_cases hk : κ u = 0
      · simp only [hk, mul_zero, zero_mul, le_refl]
      · have hus := hks hk
        have hlow : s < t-u := by linarith
        have hhigh : t-u ≤ T := by linarith [hus.1]
        nlinarith [mul_nonneg (hκnonneg u) (sub_nonneg.mpr (hcontact (t-u) hlow hhigh))]
    · have hu' : u ∉ Iio (0 : ℝ) := hu
      rw [show lower u = 0 from indicator_of_notMem hu' (fun u => A * κ u)]
      exact mul_nonneg (hκnonneg u) (hfb _).1
  have hI : (∫ u, lower u) = A / 2 := by
    rw [show lower = (Iio (0 : ℝ)).indicator (fun u => A * κ u) from rfl,
      integral_indicator measurableSet_Iio, integral_const_mul, hhalf]
    ring
  calc
    A/2 = ∫ u, lower u := hI.symm
    _ ≤ V t := integral_mono hilower (hint t) hle


/-- Two symmetric time convolutions retain a quarter of a contact level,
including at the lower endpoint and up to two kernel radii before the top. -/
private theorem symmetric_double_time_convolution_lower (κ f : ℝ → ℝ)
    (hκc : Continuous κ) (hκs : HasCompactSupport κ) (hκnonneg : ∀ u, 0 ≤ κ u)
    (hsym : ∀ u, κ (-u) = κ u) (hmass : ∫ u, κ u = 1)
    (h : ℝ) (hh : 0 < h) (hks : Function.support κ ⊆ Ioo (-h) h)
    (s T a : ℝ) (ha : 0 ≤ a) (hf : Measurable f)
    (hfb : ∀ t, 0 ≤ f t ∧ f t ≤ a)
    (hcontact : ∀ t, s < t → t ≤ T → a ≤ f t) :
    let V : ℝ → ℝ := fun t => ∫ u, κ u * f (t-u)
    let W : ℝ → ℝ := fun t => ∫ u, κ u * V (t-u)
    ∀ t, s ≤ t → t ≤ T-2*h → a/4 ≤ W t := by
  dsimp only
  let V : ℝ → ℝ := fun t => ∫ u, κ u * f (t-u)
  obtain ⟨hVm,hVb,hVlower⟩ := symmetric_time_convolution_lower κ f hκc hκs hκnonneg
    hsym hmass h hh hks s T a a ha ha hf hfb hcontact
  have hcontact' : ∀ t, s < t → t ≤ T-h → a/2 ≤ V t := by
    intro t ht hT
    exact hVlower t ht.le hT
  obtain ⟨_hWm,_hWb,hWlower⟩ := symmetric_time_convolution_lower κ V hκc hκs hκnonneg
    hsym hmass h hh hks s (T-h) (a/2) a (by linarith) ha hVm hVb hcontact'
  intro t hst htT
  have htop : t ≤ (T-h)-h := by linarith
  have h := hWlower t hst htop
  convert h using 1
  ring


/-- The canonical compact-union potential has the one- and two-fold
symmetric temporal convolution lower bounds on every source box. -/
private theorem box_union_symmetric_double_convolution_source {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) (N : ℕ)
    (lo : Fin N → PParabolic.Space n) (r s T : Fin N → ℝ)
    (hr : ∀ j, 0 < r j) (htime : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (lo j i) ((lo j i+r j))) ×ˢ Icc (s j) (T j)))
    (κ : ℝ → ℝ) (hκc : Continuous κ) (hκs : HasCompactSupport κ)
    (hκnonneg : ∀ u, 0 ≤ κ u) (hsym : ∀ u, κ (-u) = κ u) (hmass : ∫ u, κ u = 1)
    (h : ℝ) (hh : 0 < h) (hks : Function.support κ ⊆ Ioo (-h) h) :
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    let Pext : PParabolic.Space n × ℝ → ℝ := fun z => if d.bottom < z.2 then P z else 0
    let Ponce : PParabolic.Space n × ℝ → ℝ := fun z => ∫ u, κ u * Pext (z.1,z.2-u)
    let Ptwice : PParabolic.Space n × ℝ → ℝ := fun z => ∫ u, κ u * Ponce (z.1,z.2-u)
    (∀ z, d.bottom < z.2 → Pext z = P z) ∧
    (∀ z, z.2 ≤ d.bottom → Pext z = 0) ∧
    (∀ j x, x ∈ Set.pi Set.univ (fun i : Fin n => Icc (lo j i) ((lo j i+r j))) →
      ∀ t ∈ Icc (s j) (T j-h), d.height/2 ≤ Ponce (x,t)) ∧
    (∀ j x, x ∈ Set.pi Set.univ (fun i : Fin n => Icc (lo j i) ((lo j i+r j))) →
      ∀ t ∈ Icc (s j) (T j-2*h), d.height/4 ≤ Ptwice (x,t)) := by
  classical
  dsimp only
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  let Pext : PParabolic.Space n × ℝ → ℝ := fun z => if d.bottom < z.2 then P z else 0
  have hcontactRaw := (PParabolic.Capacity.Internal.Necessity.finite_cube_union_potential_contact_terminal_mass hn p hp d N lo r s T hr htime hK).2.2.1
  have hcontact (j : Fin N) (x : PParabolic.Space n)
      (hx : x ∈ Set.pi Set.univ (fun i : Fin n => Icc (lo j i) (lo j i+r j)))
      (t : ℝ) (ht : t ∈ Ioc (s j) (T j)) :
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) (x,t)).toReal = d.height := by
    have hh := hcontactRaw j (x,t) ⟨hx,ht⟩
    simpa using congrArg EReal.toReal hh
  have hbound := (PParabolic.Capacity.Internal.Necessity.compactPotential_properties hn p hp d).2.1
  have hball (j : Fin N) (x : PParabolic.Space n)
      (hx : x ∈ Set.pi Set.univ (fun i : Fin n => Icc (lo j i) ((lo j i+r j)))) :
      x ∈ PParabolic.euclideanBall d.radius ∧ d.bottom < s j := by
    have hxK : (x,s j) ∈ d.compactSet := by
      rw [hK]
      exact mem_iUnion.mpr ⟨j,hx,le_rfl,(htime j).le⟩
    exact ⟨(d.subset hxK).1,(d.subset hxK).2.1⟩
  have hsection (x : PParabolic.Space n) (hx : x ∈ PParabolic.euclideanBall d.radius) :
      Measurable (fun t => Pext (x,t)) := by
    let E : PParabolic.Space n × ℝ → EReal := PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d)
    have hlsc : LowerSemicontinuousOn E (PParabolic.Capacity.continuation d) :=
      PParabolic.Supersolutions.Internal.Comparison.pointwiseBalayage_lsc p d.radius d.bottom d.radius_pos
        (PParabolic.Capacity.obstacle d) (PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_bounds p d).1
    let I := Ioi d.bottom
    let φ : I → PParabolic.Space n × ℝ := fun t => (x,t.val)
    have hφ : Continuous φ := continuous_const.prodMk continuous_subtype_val
    have hmap : MapsTo φ univ (PParabolic.Capacity.continuation d) := by
      intro t _; exact ⟨hx,t.property⟩
    have hls : LowerSemicontinuous (fun t : I => E (φ t)) := by
      apply lowerSemicontinuousOn_univ_iff.mp
      exact hlsc.comp hφ.continuousOn hmap
    let f : I → ℝ := fun t => (E (φ t)).toReal
    have hf : Measurable f := hls.measurable.ereal_toReal
    let ext : ℝ → ℝ := Function.extend (Subtype.val : I → ℝ) f (fun _ => 0)
    have hm : Measurable ext :=
      (MeasurableEmbedding.subtype_coe measurableSet_Ioi).measurable_extend hf measurable_const
    have heq : (fun t => Pext (x,t)) = ext := by
      funext t
      by_cases ht : d.bottom < t
      · have ht' := Subtype.coe_injective.extend_apply f (fun _ => 0) ⟨t,ht⟩
        simpa only [Pext,if_pos ht,ext,f,φ,E,P] using ht'.symm
      · have hnot : ¬∃ q : I, q.val = t := by
          rintro ⟨q,hq⟩
          exact ht (hq ▸ q.property)
        have he := Function.extend_apply' f (fun _ => 0) t hnot
        simpa only [Pext,if_neg ht,ext] using he.symm
    rw [heq]
    exact hm
  have hbounded (x : PParabolic.Space n) (hx : x ∈ PParabolic.euclideanBall d.radius) :
      ∀ t, 0 ≤ Pext (x,t) ∧ Pext (x,t) ≤ d.height := by
    intro t
    by_cases ht : d.bottom < t
    · simpa only [Pext,if_pos ht,P] using hbound (x,t) ⟨hx,ht⟩
    · simpa only [Pext,if_neg ht] using (show 0 ≤ (0 : ℝ) ∧ 0 ≤ d.height from ⟨le_rfl,d.height_pos.le⟩)
  have hone (j : Fin N) (x : PParabolic.Space n)
      (hx : x ∈ Set.pi Set.univ (fun i : Fin n => Icc (lo j i) ((lo j i+r j)))) := by
    have ⟨hxball,hbs⟩ := hball j x hx
    have hc : ∀ t, s j < t → t ≤ T j → d.height ≤ Pext (x,t) := by
      intro t hst htT
      have ht : d.bottom < t := hbs.trans hst
      simpa only [Pext,if_pos ht,P] using (le_of_eq (hcontact j x hx t ⟨hst,htT⟩).symm)
    exact symmetric_time_convolution_lower κ (fun t => Pext (x,t)) hκc hκs hκnonneg
      hsym hmass h hh hks (s j) (T j) d.height d.height d.height_pos.le d.height_pos.le
      (hsection x hxball) (hbounded x hxball) hc
  refine ⟨?_,?_,?_,?_⟩
  · intro z hz
    simp only [if_pos hz]
  · intro z hz
    simp only [if_neg (not_lt_of_ge hz)]
  · intro j x hx t ht
    exact (hone j x hx).2.2 t ht.1 ht.2
  · intro j x hx t ht
    have ⟨hxball,hbs⟩ := hball j x hx
    have hc : ∀ q, s j < q → q ≤ T j → d.height ≤ Pext (x,q) := by
      intro q hsq hqT
      have hq : d.bottom < q := hbs.trans hsq
      simpa only [Pext,if_pos hq,P] using (le_of_eq (hcontact j x hx q ⟨hsq,hqT⟩).symm)
    exact symmetric_double_time_convolution_lower κ (fun q => Pext (x,q))
      hκc hκs hκnonneg hsym hmass h hh hks (s j) (T j) d.height d.height_pos.le
      (hsection x hxball) (hbounded x hxball) hc t ht.1 ht.2

end Wiener.Necessity
