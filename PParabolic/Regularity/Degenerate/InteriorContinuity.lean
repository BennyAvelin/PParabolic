/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ForcedCenteredIteration
public import PParabolic.Regularity.Comparison.DegenerateStartingCylinder
public import PParabolic.Regularity.Power.BallCaccioppoli
public import PParabolic.Equation.Weak.ParabolicDifferentiation
public import PParabolic.Regularity.Degenerate.MeasureToPoint
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Weak

private theorem spatialLength_le_n_mul_of_coordinate_bounds {n : ℕ} (hn : 1 ≤ n)
    {x y : PParabolic.Space n} {r : ℝ} (hr : 0 ≤ r)
    (hcoord : ∀ i, |y i - x i| ≤ r) :
    PParabolic.spatialLength (y-x) ≤ (n : ℝ)*r := by
  have hsq (i : Fin n) : (y i-x i)^2 ≤ r^2 := by
    have h := hcoord i
    have ha : 0 ≤ |y i-x i| := abs_nonneg _
    nlinarith [sq_nonneg (r-|y i-x i|), sq_abs (y i-x i), hr, h, ha]
  have hsum : (∑ i : Fin n, (y i-x i)^2) ≤ (n : ℝ)*r^2 := by
    calc
      (∑ i : Fin n, (y i-x i)^2) ≤ ∑ i : Fin n, r^2 :=
        Finset.sum_le_sum (fun i _ => hsq i)
      _ = (n : ℝ)*r^2 := by simp
  unfold PParabolic.spatialLength
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · calc
      (∑ i : Fin n, (y i-x i)^2) ≤ (n : ℝ)*r^2 := hsum
      _ ≤ ((n : ℝ)*r)^2 := by
        have hnR : 1 ≤ (n:ℝ) := by exact_mod_cast hn
        calc
          (n:ℝ)*r^2 ≤ ((n:ℝ)*(n:ℝ))*r^2 := by
            exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg r)
          _ = ((n:ℝ)*r)^2 := by ring

private theorem spatialLength_sub_triangle {n : ℕ} (x y z : PParabolic.Space n) :
    PParabolic.spatialLength (x-z) ≤ PParabolic.spatialLength (x-y)+PParabolic.spatialLength (y-z) := by
  simp only [PParabolic.Analysis.spatialLength_eq_norm]
  have hh := norm_add_le (PParabolic.HilbertVec.ofVecL n (x-y))
    (PParabolic.HilbertVec.ofVecL n (y-z))
  rw [← map_add, sub_add_sub_cancel] at hh
  exact hh

private theorem symmetricParabolicBox_eq_measureToPointCylinder {n : ℕ}
    (q : PParabolic.Exponent) (z : PParabolic.Space n × ℝ) (r : ℝ) :
    PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox q z r =
      PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder z.1 z.2 r q := by
  ext y
  change ((∀ i, |y.1 i-z.1 i| < r) ∧ |y.2-z.2| < r^q.val) ↔
    ((∀ i, |y.1 i-z.1 i| < r) ∧
      z.2-Real.rpow r q.val < y.2 ∧ y.2 < z.2+Real.rpow r q.val)
  have hrpow : r^q.val = Real.rpow r q.val := rfl
  constructor
  · rintro ⟨hx, ht⟩
    rw [hrpow] at ht
    have ht' := abs_lt.mp ht
    exact ⟨hx, by linarith, by linarith⟩
  · rintro ⟨hx, ht₁, ht₂⟩
    refine ⟨hx, ?_⟩
    rw [hrpow, abs_lt]
    constructor <;> linarith

private theorem symmetricParabolicBox_volume {n : ℕ} (q : PParabolic.Exponent)
    (z : PParabolic.Space n × ℝ) {r : ℝ} (hr : 0 < r) :
    volume (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox q z r) =
      ENNReal.ofReal ((2*r)^n * (2*Real.rpow r q.val)) := by
  rw [symmetricParabolicBox_eq_measureToPointCylinder q z r]
  exact PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointCylinder_volume q z.1 z.2 hr.le

private theorem interval_midpoint_ae_difference_bound {n : ℕ}
    (Q : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ) (z : PParabolic.Space n × ℝ)
    {lo hi c width : ℝ}
    (hwidth : hi-lo=width) (hlo : lo≤c) (hhi : c≤hi)
    (hInt : Integrable u (volume.restrict Q))
    (hQvol : 0 < volume Q) (hQfin : volume Q < ∞)
    (hbound : ∀ᵐ y ∂volume.restrict Q, lo≤u y ∧ u y≤hi) :
    |c-u z| ≤ width + (volume Q).toReal⁻¹ *
      ∫ y in Q, |u y-u z| := by
  let μ := volume.restrict Q
  let V : ℝ := (volume Q).toReal
  have hV : 0 < V := ENNReal.toReal_pos (ne_of_gt hQvol) hQfin.ne
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hQfin.ne
  have hμ : μ.real Set.univ = V := by
    rw [measureReal_def, Measure.restrict_apply_univ]
  have hdeviationInt : Integrable (fun y => |u y-u z|) μ := by
    have hsub := hInt.sub (integrable_const (u z))
    simpa [Real.norm_eq_abs] using hsub.norm
  have hconstantInt : Integrable (fun _ : PParabolic.Space n × ℝ => |c-u z|) μ :=
    integrable_const _
  have hsumInt : Integrable (fun y => width+|u y-u z|) μ :=
    (integrable_const width).add hdeviationInt
  have hpoint : ∀ᵐ y ∂μ, |c-u z| ≤ width+|u y-u z| := by
    filter_upwards [hbound] with y hy
    have hcuy : |c-u y|≤width := by
      rw [abs_le]
      constructor <;> nlinarith [hwidth, hlo, hhi, hy.1, hy.2]
    calc
      |c-u z| = |(c-u y)+(u y-u z)| := by congr 1; ring
      _ ≤ |c-u y|+|u y-u z| := abs_add_le _ _
      _ ≤ width+|u y-u z| := by nlinarith [hcuy]
  have hmono := integral_mono_ae hconstantInt hsumInt hpoint
  rw [integral_const, hμ, smul_eq_mul] at hmono
  rw [integral_add (integrable_const width) hdeviationInt, integral_const, hμ,
    smul_eq_mul] at hmono
  have hset : (∫ y in Q, |u y-u z|) = ∫ y, |u y-u z| ∂μ := rfl
  rw [hset]
  have hrepr : width+V⁻¹*∫ y, |u y-u z| ∂μ =
      (width*V+∫ y, |u y-u z| ∂μ)/V := by
    field_simp [ne_of_gt hV]
  rw [hrepr]
  apply (le_div_iff₀ hV).2
  simpa [V, mul_comm] using hmono

/-- The source interior oscillation argument, assembled on the original
bounded-forcing data. The value at each point is the limit of that point's
forced iteration midpoint sequence. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_degenerate_interior_continuous_representative
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (R0 b T F M : ℝ) (hR0 : 0 < R0) (_hbT : b < T)
    (hF : 0 ≤ F) (hM : 0 ≤ M)
    (u f : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hLocal : PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p (PParabolic.euclideanBall R0) b T u G)
    (hfmeas : AEStronglyMeasurable f
      (volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R0) b T)))
    (hfBound : ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R0) b T), |f z|≤F)
    (heq : ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R0) b T),
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val)
        (volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R0) b T)) ∧
      Integrable (fun z => f z*φ.val z)
        (volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R0) b T)) ∧
      (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R0) b T)) =
        ∫ z, f z*φ.val z ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R0) b T))
    (huBound : ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R0) b T), |u z|≤M) :
    ∃ v : (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R0) b T) → ℝ,
      Continuous v ∧
      ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R0) b T),
        ∀ hz : z∈PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R0) b T, v ⟨z,hz⟩=u z := by
  classical
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall R0
  let U : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder D b T
  obtain ⟨K,cf,θ,σ,hK,hcf,hθ,hσ,hscale,hforceScale,hβ,hcore⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_degenerate_forced_centered_oscillation_neighborhoods hn p hp
  let β : ℝ := p.val+(2-p.val)*Real.log θ/Real.log σ
  have hβeq : β=p.val+(2-p.val)*Real.log θ/Real.log σ := rfl
  have hβgt : 1<β := by simpa [β] using hβ
  let q : PParabolic.Exponent := ⟨β,hβgt⟩
  have hDopen : IsOpen D := by
    simpa only [D, PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq] using
      PParabolic.Regularity.Internal.LocalEnergy.Hot.isOpen_spatialBall (0 : PParabolic.Space n) R0
  have hUopen : IsOpen U := hDopen.prod isOpen_Ioo
  have hDcompact : IsCompact (closure D) := by
    simpa [D, PParabolic.euclideanBall] using
      PParabolic.Regularity.Internal.LocalEnergy.Power.isCompact_closure_spatialLength_ball (0 : PParabolic.Space n) R0
  have hDbounded : Bornology.IsBounded D := hDcompact.isBounded.subset subset_closure
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hDbounded.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo b T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure]
    infer_instance
  have hMeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T=volume.restrict U := by
    change (volume.restrict D).prod (volume.restrict (Ioo b T)) =
      volume.restrict (D ×ˢ Ioo b T)
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hBoundμ : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, |u z|≤M := by
    rw [hMeasure]
    exact huBound
  have hIntμ : Integrable u (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
    apply Integrable.mono' (integrable_const M) hLocal.value_aestronglyMeasurable
    filter_upwards [hBoundμ] with z hz
    simpa only [Real.norm_eq_abs, abs_of_nonneg hM] using hz
  have hIntU : Integrable u (volume.restrict U) := by
    rw [← hMeasure]
    exact hIntμ
  have hLocInt : LocallyIntegrableOn u U volume := by
    intro z hz
    refine ⟨U, nhdsWithin_le_nhds (hUopen.mem_nhds hz), hIntU⟩
  have hLeb := PParabolic.Equation.Internal.LocalEnergy.Degenerate.ae_parabolic_lebesgue_point q U hUopen u hLocInt
  let Hfun : ℝ → ℝ → ℕ → ℝ := fun R ω j =>
    K*(θ^j*ω)^(2-p.val)*(σ^j*R)^p.val
  let Nfun : U → ℝ → ℝ → ℕ → Set (PParabolic.Space n × ℝ) := fun z R ω j =>
    PParabolic.Regularity.LocalEnergy.Hot.spatialBall z.val.1 (8*(σ^j*R)) ×ˢ
      Ioo (z.val.2-Hfun R ω j/2) (z.val.2+Hfun R ω j/2)
  have hPacket (z : U) : ∃ R ω : ℝ, 0<R ∧ 0<ω ∧
      ∃ lo hi : ℕ→ℝ, ∃ c : ℝ,
        (∀ j, hi j-lo j=θ^j*ω) ∧
        (∀ j, ∀ᵐ y ∂volume.restrict (Nfun z R ω j),
          lo j≤u y ∧ u y≤hi j) ∧
        (∀ j, lo j≤c ∧ c≤hi j) ∧
        Tendsto (fun j => (lo j+hi j)/2) atTop (𝓝 c) ∧
        Tendsto (fun j => σ^j*R) atTop (𝓝 0) ∧
        Tendsto (fun j => Hfun R ω j) atTop (𝓝 0) := by
    rcases z.property with ⟨hx,ht⟩
    have hKpos : 0<K := by linarith [hK]
    obtain ⟨R,ω,hR,hω,hBcompact,hBD,hforce,hamp,hH0pos,htime, htops⟩ :=
      PParabolic.Regularity.Internal.Comparison.exists_degenerate_starting_cylinder p hp R0 b T F K cf M
        hR0 hF hKpos hcf hM z.val.1 hx z.val.2 ht u huBound
    let H0 : ℝ := K*ω^(2-p.val)*R^p.val
    have hH0 : 0<H0 := by simpa [H0] using hH0pos
    have hBopen : IsOpen (PParabolic.Regularity.LocalEnergy.Hot.spatialBall z.val.1 (8*R)) :=
      PParabolic.Regularity.Internal.LocalEnergy.Hot.isOpen_spatialBall z.val.1 (8*R)
    let a : ℝ := z.val.2-H0
    let ctime : ℝ := z.val.2+H0/2
    let B : Set (PParabolic.Space n) := PParabolic.Regularity.LocalEnergy.Hot.spatialBall z.val.1 (8*R)
    let U0 : Set (PParabolic.Space n × ℝ) := B ×ˢ Ioo a ctime
    have htimeleft := htime ⟨le_rfl, by linarith [hH0pos]⟩
    have htimeright := htime ⟨by linarith [hH0pos], le_rfl⟩
    have hba : b<a := by dsimp [a]; linarith [htimeleft.1]
    have hac : a<ctime := by dsimp [a,ctime]; linarith
    have hcT : ctime<T := by dsimp [ctime]; linarith [htimeright.2]
    have hU0sub : U0⊆U := by
      intro y hy
      refine ⟨hBD (subset_closure hy.1), ?_⟩
      have htm : y.2 ∈ Icc (z.val.2-2*H0) (z.val.2+H0) := by
        have hytime : z.val.2-H0<y.2 ∧ y.2<z.val.2+H0/2 := by
          simpa [U0,B,a,ctime] using hy.2
        constructor <;> linarith [hytime.1,hytime.2,hH0]
      exact htime htm
    have hEnergy : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p B a ctime u G :=
      hLocal.localEnergy B hBopen hBcompact hBD a ctime hba hac hcT
    have hfmeas0 : AEStronglyMeasurable f (volume.restrict U0) :=
      hfmeas.mono_measure (Measure.restrict_mono hU0sub le_rfl)
    have hfBound0 : ∀ᵐ y ∂volume.restrict U0, |f y|≤F :=
      ae_mono (Measure.restrict_mono hU0sub le_rfl) hfBound
    have huBound0 : ∀ᵐ y ∂volume.restrict U0, |u y|≤M :=
      ae_mono (Measure.restrict_mono hU0sub le_rfl) huBound
    have heq0 := PParabolic.Regularity.Internal.LocalEnergy.Weak.forced_equation_restrict_tests hU0sub heq
    obtain ⟨lo,hi,c,hwidth,hbounds,_hintervals,_hCauchy,hmid,hcmem,hRlim,hHlim⟩ :=
      hcore z.val.1 z.val.2 R ω F M hR hω hF hM hamp hforce u f G
        hEnergy hfmeas0 hfBound0 heq0 huBound0
    exact ⟨R,ω,hR,hω,lo,hi,c,hwidth,by
      simpa only [Nfun,Hfun] using hbounds,hcmem,hmid,hRlim,hHlim⟩
  choose R ω hR hω lo hi c hwidth hbounds hcmem hmid hRlim hHlim using hPacket
  let v : U→ℝ := c
  have hthetaPow : Tendsto (fun j : ℕ => θ^j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hθ.1.le hθ.2
  have hwidthLim (z : U) : Tendsto (fun j : ℕ => θ^j*ω z) atTop (𝓝 0) := by
    simpa [mul_comm] using tendsto_const_nhds.mul hthetaPow
  have hNopen (z : U) (j : ℕ) : IsOpen (Nfun z (R z) (ω z) j) :=
    (PParabolic.Regularity.Internal.LocalEnergy.Hot.isOpen_spatialBall _ _).prod isOpen_Ioo
  have hNheightPos (z : U) (j : ℕ) : 0<Hfun (R z) (ω z) j := by
    dsimp [Hfun]
    exact mul_pos (mul_pos (by linarith [hK])
      (Real.rpow_pos_of_pos (mul_pos (pow_pos hθ.1 j) (hω z)) _))
      (Real.rpow_pos_of_pos (mul_pos (pow_pos hσ.1 j) (hR z)) _)
  have hNcenter (z : U) (j : ℕ) : z.val ∈ Nfun z (R z) (ω z) j := by
    refine ⟨?_, ?_⟩
    · change PParabolic.spatialLength (z.val.1-z.val.1)<8*(σ^j*R z)
      rw [sub_self]
      have hrad : 0<8*(σ^j*R z) :=
        mul_pos (by norm_num) (mul_pos (pow_pos hσ.1 j) (hR z))
      simpa [PParabolic.Analysis.spatialLength_eq_norm] using hrad
    · rw [mem_Ioo]
      constructor <;> linarith [hNheightPos z j]
  have hNne (z : U) (j : ℕ) : volume (Nfun z (R z) (ω z) j) ≠ 0 :=
    (hNopen z j).measure_ne_zero volume ⟨z.val,hNcenter z j⟩
  have hvalueMem (z0 z : U) (j : ℕ)
      (hz : z.val.1 ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall z0.val.1 (4*(σ^j*R z0)) ∧
        z.val.2 ∈ Ioo (z0.val.2-Hfun (R z0) (ω z0) j/4)
          (z0.val.2+Hfun (R z0) (ω z0) j/4)) :
      lo z0 j≤c z ∧ c z≤hi z0 j := by
    let R0j := σ^j*R z0
    let H0j := Hfun (R z0) (ω z0) j
    let W : Set (PParabolic.Space n×ℝ) := Nfun z0 (R z0) (ω z0) j
    let x0 := z0.val.1
    let t0 := z0.val.2
    have hxmargin : PParabolic.spatialLength (z.val.1-x0)<4*R0j := by
      have hx := hz.1
      simp only [PParabolic.Regularity.LocalEnergy.Hot.spatialBall] at hx
      simpa [x0,R0j] using hx
    have htmargin : |z.val.2-t0|<H0j/4 := by
      have ht := hz.2
      rw [mem_Ioo] at ht
      rw [abs_lt]
      constructor <;> dsimp [H0j] at ht ⊢ <;> linarith
    have hspaceSmall : ∀ᶠ k : ℕ in atTop,
        8*(σ^k*R z)<4*R0j := by
      have hlim := hRlim z
      have hR0jpos : 0<R0j := mul_pos (pow_pos hσ.1 j) (hR z0)
      have hnear := hlim.mul_const 8 |>.eventually
        (Iio_mem_nhds (show (0:ℝ)*8 < 4*R0j by nlinarith [hR0jpos]))
      filter_upwards [hnear] with k hk
      simpa [R0j,mul_assoc,mul_comm,mul_left_comm] using hk
    have htimeSmall : ∀ᶠ k : ℕ in atTop,
        Hfun (R z) (ω z) k/2<H0j/4 := by
      have hlim := hHlim z
      have hH0jpos : 0<H0j := by simpa [H0j] using hNheightPos z0 j
      have hnear := hlim.div_const 2 |>.eventually
        (Iio_mem_nhds (show (0:ℝ)/2 < H0j/4 by linarith [hH0jpos]))
      filter_upwards [hnear] with k hk
      simpa [H0j] using hk
    obtain ⟨k0,hk0⟩ := Filter.eventually_atTop.1 (hspaceSmall.and htimeSmall)
    have hsubset (k : ℕ) (hk : k0≤k) :
        Nfun z (R z) (ω z) k⊆W := by
      intro y hy
      refine ⟨?_, ?_⟩
      · simp only [PParabolic.Regularity.LocalEnergy.Hot.spatialBall]
        change PParabolic.spatialLength (y.1-z0.val.1)<8*(σ^j*R z0) at ⊢
        have htri := Wiener.LocalEnergy.Weak.spatialLength_sub_triangle y.1 z.val.1 z0.val.1
        have hrad := (hk0 k hk).1
        have hyx := hy.1
        simp only [PParabolic.Regularity.LocalEnergy.Hot.spatialBall] at hyx
        calc
          PParabolic.spatialLength (y.1-z0.val.1) ≤ PParabolic.spatialLength (y.1-z.val.1)+
              PParabolic.spatialLength (z.val.1-z0.val.1) := htri
          _ < 8*(σ^j*R z0) := by dsimp [R0j] at *; linarith [hrad,hyx,hxmargin]
      · change y.2∈Ioo (t0-H0j/2) (t0+H0j/2)
        have hytimes := hy.2
        rw [mem_Ioo] at hytimes ⊢
        have ht := (hk0 k hk).2
        dsimp [H0j] at ht
        have hyabs : |y.2-z.val.2|<Hfun (R z) (ω z) k/2 := by
          rw [abs_lt]
          constructor <;> linarith [hytimes.1,hytimes.2]
        have htri : |y.2-t0|≤|y.2-z.val.2|+|z.val.2-t0| := by
          calc
            |y.2-t0| = |(y.2-z.val.2)+(z.val.2-t0)| := by congr 1; ring
            _ ≤ |y.2-z.val.2|+|z.val.2-t0| := abs_add_le _ _
        have hyt : |y.2-t0|<H0j/2 := by nlinarith [hyabs, ht, htmargin]
        constructor <;> dsimp [t0] at * <;> linarith [abs_lt.mp hyt]
    have hmeet (k : ℕ) (hk : k0≤k) :
        ∃ a : ℝ, lo z0 j≤a ∧ a≤hi z0 j ∧ lo z k≤a ∧ a≤hi z k := by
      let Q := Nfun z (R z) (ω z) k
      have hQopen : IsOpen Q := hNopen z k
      have hQne : volume Q≠0 := hNne z k
      have hlocal : ∀ᵐ y ∂volume.restrict Q, lo z k≤u y∧u y≤hi z k :=
        hbounds z k
      have hcentral : ∀ᵐ y ∂volume.restrict Q, lo z0 j≤u y∧u y≤hi z0 j :=
        ae_mono (Measure.restrict_mono (hsubset k hk) le_rfl) (hbounds z0 j)
      obtain ⟨y,_hy,hylocal⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hQne
        (hlocal.and hcentral)
      exact ⟨u y,hylocal.2.1,hylocal.2.2,hylocal.1.1,hylocal.1.2⟩
    have hmeetBounds (k : ℕ) (hk : k0≤k) :
        lo z0 j-(θ^k*ω z)≤c z ∧ c z≤hi z0 j+(θ^k*ω z) := by
      obtain ⟨a,ha0,h0a,hak,hka⟩ := hmeet k hk
      have hcenterk := hcmem z k
      have hwidthk := hwidth z k
      constructor <;> nlinarith [hwidthk,hcenterk.1,hcenterk.2]
    have hmeetEventually : ∀ᶠ k : ℕ in atTop,
        lo z0 j-(θ^k*ω z)≤c z ∧ c z≤hi z0 j+(θ^k*ω z) := by
      filter_upwards [Filter.eventually_atTop.2 ⟨k0,fun k hk => hmeetBounds k hk⟩]
        with k hk
      exact hk
    have hlowerlim : Tendsto (fun k : ℕ => lo z0 j-(θ^k*ω z)) atTop (𝓝 (lo z0 j)) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub (hwidthLim z)
    have hupperlim : Tendsto (fun k : ℕ => hi z0 j+(θ^k*ω z)) atTop (𝓝 (hi z0 j)) := by
      simpa only [add_zero] using tendsto_const_nhds.add (hwidthLim z)
    constructor
    · apply le_of_tendsto_of_tendsto hlowerlim tendsto_const_nhds
      filter_upwards [hmeetEventually] with k hk
      exact hk.1
    · apply le_of_tendsto_of_tendsto tendsto_const_nhds hupperlim
      filter_upwards [hmeetEventually] with k hk
      exact hk.2
  have hW (z0 : U) (j : ℕ) :
      {z : U | z.val ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall z0.val.1 (4*(σ^j*R z0)) ×ˢ
        Ioo (z0.val.2-Hfun (R z0) (ω z0) j/4)
          (z0.val.2+Hfun (R z0) (ω z0) j/4)} ∈ 𝓝 z0 := by
    let W : Set (PParabolic.Space n×ℝ) := PParabolic.Regularity.LocalEnergy.Hot.spatialBall z0.val.1 (4*(σ^j*R z0)) ×ˢ
      Ioo (z0.val.2-Hfun (R z0) (ω z0) j/4)
        (z0.val.2+Hfun (R z0) (ω z0) j/4)
    have hOpen : IsOpen W := (PParabolic.Regularity.Internal.LocalEnergy.Hot.isOpen_spatialBall _ _).prod isOpen_Ioo
    have hz : z0.val∈W := by
      refine ⟨?_,?_⟩
      · simp only [PParabolic.Regularity.LocalEnergy.Hot.spatialBall]
        change PParabolic.spatialLength (z0.val.1-z0.val.1)<4*(σ^j*R z0)
        rw [sub_self]
        have hradpos : 0<σ^j*R z0 := mul_pos (pow_pos hσ.1 j) (hR z0)
        have htarget : 0<4*(σ^j*R z0) := mul_pos (by norm_num) hradpos
        simpa [PParabolic.Analysis.spatialLength_eq_norm] using htarget
      · rw [mem_Ioo]
        constructor <;> linarith [hNheightPos z0 j]
    change {z : U | z.val∈W} ∈ 𝓝 z0
    exact (hOpen.preimage continuous_subtype_val).mem_nhds hz
  have hcontinuous : Continuous v := by
    apply continuous_iff_continuousAt.mpr
    intro z0
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    have hsmallWidth : ∀ᶠ j : ℕ in atTop, θ^j*ω z0<ε := by
      have hnear := (Metric.tendsto_nhds.1 (hwidthLim z0)) ε hε
      filter_upwards [hnear] with j hj
      have hpos : 0≤θ^j*ω z0 := mul_nonneg (pow_nonneg hθ.1.le j) (hω z0).le
      simpa only [Real.dist_eq,sub_zero,abs_of_nonneg hpos] using hj
    obtain ⟨j,hj⟩ := Filter.Eventually.exists hsmallWidth
    obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (hW z0 j)
    refine ⟨δ,hδ,?_⟩
    intro z hdist
    have hz := hball (Metric.mem_ball.mpr hdist)
    have hmem := hvalueMem z0 z j hz
    have hcenter := hcmem z0 j
    have hdist' : dist (v z) (v z0)≤hi z0 j-lo z0 j := by
      rw [Real.dist_eq,abs_le]
      constructor <;> dsimp [v] <;> linarith [hmem.1,hmem.2,hcenter.1,hcenter.2]
    exact lt_of_le_of_lt hdist' (by rw [hwidth z0 j]; exact hj)
  have hboxSubset (z : U) (j : ℕ) :
      PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox q z.val
        (min (σ^j*R z/(8*(n:ℝ))) (min (Hfun (R z) (ω z) j/4) (1/2))) ⊆
        Nfun z (R z) (ω z) j := by
    intro y hy
    let r := min (σ^j*R z/(8*(n:ℝ))) (min (Hfun (R z) (ω z) j/4) (1/2))
    have hrpos : 0<r := by
      dsimp [r]
      apply lt_min
      · exact div_pos (mul_pos (pow_pos hσ.1 j) (hR z)) (by positivity)
      · apply lt_min
        · exact div_pos (hNheightPos z j) (by norm_num)
        · norm_num
    have hrc : r≤σ^j*R z/(8*(n:ℝ)) := min_le_left _ _
    have hrH : r≤Hfun (R z) (ω z) j/4 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hrone : r≤1/2 := le_trans (min_le_right _ _) (min_le_right _ _)
    have hR : 0<σ^j*R z := mul_pos (pow_pos hσ.1 j) (hR z)
    have hpow : Real.rpow r q.val≤r := by
      change r^q.val≤r
      simpa [q,Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hrpos
        (le_trans hrone (by norm_num)) hβgt.le
    change (∀ i, |y.1 i-z.val.1 i|<r)∧|y.2-z.val.2|<Real.rpow r q.val at hy
    refine ⟨?_,⟨?_,?_⟩⟩
    · simp only [PParabolic.Regularity.LocalEnergy.Hot.spatialBall]
      change PParabolic.spatialLength (y.1-z.val.1)<8*(σ^j*R z)
      have hcoord : ∀ i, |y.1 i-z.val.1 i|≤r := fun i => (hy.1 i).le
      have hlength := Wiener.LocalEnergy.Weak.spatialLength_le_n_mul_of_coordinate_bounds (by omega) hrpos.le hcoord
      change PParabolic.spatialLength (y.1-z.val.1)<8*(σ^j*R z)
      have hnr : (n:ℝ)*r≤σ^j*R z/8 := by
        have hmul : (8*(n:ℝ))*r≤σ^j*R z := by
          simpa only [mul_comm] using
            (le_div_iff₀ (by positivity : (0:ℝ)<8*(n:ℝ))).1 hrc
        apply (le_div_iff₀ (by norm_num : (0:ℝ)<8)).2
        nlinarith [hmul]
      linarith
    · change z.val.2-Hfun (R z) (ω z) j/2<y.2
      have := hy.2
      rw [abs_lt] at this
      linarith [hpow,hrH]
    · change y.2<z.val.2+Hfun (R z) (ω z) j/2
      have := hy.2
      rw [abs_lt] at this
      linarith [hpow,hrH]
  have hAEeq : ∀ᵐ z ∂volume.restrict U,
      ∀ hz : z∈U, v ⟨z,hz⟩=u z := by
    filter_upwards [hLeb,ae_restrict_mem hUopen.measurableSet] with z hzLeb hzU
    let z' : U := ⟨z,hzU⟩
    let rseq : ℕ→ℝ := fun j =>
      min (σ^j*R z'/(8*(n:ℝ))) (min (Hfun (R z') (ω z') j/4) (1/2))
    have hrpos (j : ℕ) : 0<rseq j := by
      dsimp [rseq]
      apply lt_min
      · exact div_pos (mul_pos (pow_pos hσ.1 j) (hR z')) (by positivity)
      · apply lt_min
        · exact div_pos (hNheightPos z' j) (by norm_num)
        · norm_num
    have hrle (j : ℕ) : rseq j≤σ^j*R z'/(8*(n:ℝ)) := by
      dsimp [rseq]; exact min_le_left _ _
    have hrlim : Tendsto rseq atTop (𝓝 0) := by
      have hRsmall : Tendsto (fun j : ℕ => σ^j*R z'/(8*(n:ℝ))) atTop (𝓝 0) := by
        have hRsmall0 := (hRlim z').const_mul ((8*(n:ℝ))⁻¹)
        have hfunEq : (fun j : ℕ => σ^j*R z'/(8*(n:ℝ))) =
            (fun j => (8*(n:ℝ))⁻¹*(σ^j*R z')) := by
          funext j
          rw [div_eq_mul_inv]
          ring
        rw [hfunEq]
        simpa using hRsmall0
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hRsmall
        (fun j => (hrpos j).le) hrle
    have hrwithin : Tendsto rseq atTop (𝓝[>] (0:ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hrlim,Filter.Eventually.of_forall hrpos⟩
    have havg := hzLeb.comp hrwithin
    have hwlim := hwidthLim z'
    have hQsubsetU : ∀ᶠ j : ℕ in atTop,
        PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox q z (rseq j) ⊆ U := by
      exact hrwithin.eventually (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox_eventually_subset q z U
        (hUopen.mem_nhds hzU))
    have hineq : ∀ᶠ j : ℕ in atTop, |c z'-u z|≤θ^j*ω z'+
        (volume (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox q z (rseq j))).toReal⁻¹ *
          ∫ y in PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox q z (rseq j), |u y-u z| := by
      filter_upwards [hQsubsetU] with j hQU
      let Q := PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox q z (rseq j)
      have hQsubset : Q⊆Nfun z' (R z') (ω z') j := by
        simpa only [Q,rseq] using hboxSubset z' j
      have hQbound : ∀ᵐ y ∂volume.restrict Q,
          lo z' j≤u y∧u y≤hi z' j :=
        ae_mono (Measure.restrict_mono hQsubset le_rfl) (hbounds z' j)
      have hIntQ : Integrable u (volume.restrict Q) :=
        hIntU.mono_measure (Measure.restrict_mono hQU le_rfl)
      have hQvol := Wiener.LocalEnergy.Weak.symmetricParabolicBox_volume q z (hrpos j)
      have hQvolpos : 0<volume Q := by
        rw [hQvol]
        apply ENNReal.ofReal_pos.mpr
        exact mul_pos (pow_pos (mul_pos (by norm_num) (hrpos j)) n)
          (mul_pos (by norm_num) (Real.rpow_pos_of_pos (hrpos j) q.val))
      have hQvolfin : volume Q<∞ := by rw [hQvol]; exact ENNReal.ofReal_lt_top
      exact Wiener.LocalEnergy.Weak.interval_midpoint_ae_difference_bound Q u z
        (hwidth z' j) (hcmem z' j).1 (hcmem z' j).2 hIntQ hQvolpos hQvolfin hQbound
    have hsumlim : Tendsto (fun j : ℕ => θ^j*ω z'+
        (volume (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox q z (rseq j))).toReal⁻¹ *
          ∫ y in PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox q z (rseq j), |u y-u z|)
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, add_zero] using hwlim.add havg
    have hleft : |c z'-u z|≤0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hsumlim
        hineq
    have hzero : c z'=u z := by
      have := abs_nonneg (c z'-u z)
      have hAbs : |c z'-u z|=0 := le_antisymm hleft this
      exact sub_eq_zero.mp (abs_eq_zero.mp hAbs)
    intro hz
    have hzEq : (⟨z,hz⟩ : U)=z' := Subtype.ext rfl
    change c ⟨z,hz⟩=u z
    rw [hzEq]
    exact hzero
  refine ⟨v,hcontinuous,?_⟩
  simpa [U,D] using hAEeq

end Wiener.LocalEnergy.Weak
