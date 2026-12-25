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
public import PParabolic.Regularity.Degenerate.Cold.LiteralDefinitions
import PParabolic.Regularity.Moser.Cutoff.Measures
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

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_cold_small_moment_split_constants (n : ℕ) (p sigma : ℝ)
    (hsigma : 0 < sigma) :
    ∃ C1 C2 C3 : ℝ, 0 < C1 ∧ 0 < C2 ∧ 0 < C3 ∧
      ∀ u : PParabolic.Space n × ℝ → ℝ,
      (∀ᵐ t ∂volume.restrict (Ioo 0 ((2 : ℝ)^p)),
        AEStronglyMeasurable (fun x => u (x,t)) (volume.restrict (PParabolic.euclideanBall (n := n) 2)) ∧
        (∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall (n := n) 2), 0 ≤ u (x,t))) →
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldTail p sigma u →
      let delta := sigma/(2+2*sigma)
      let lambda0 := 1+8*((8 : ℝ)^(1/sigma))^(1+sigma)
      ∀ᵐ t ∂volume.restrict (Ioo 0 ((2 : ℝ)^p)),
        IntegrableOn (fun x => (u (x,t)+1)^delta) (PParabolic.euclideanBall (n := n) 2) ∧
        IntegrableOn (fun l : ℝ => l^(delta-1)*
          (volume {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall 2 ∧ l < u (x,t)+1}).toReal) (Ioi 0) ∧
        (∫ x in PParabolic.euclideanBall (n := n) 2, (u (x,t)+1)^delta) =
          delta*(∫ l in Ioi (0 : ℝ), l^(delta-1)*
            (volume {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall 2 ∧ l < u (x,t)+1}).toReal) ∧
        (∫ x in PParabolic.euclideanBall (n := n) 2, (u (x,t)+1)^delta) ≤
          C1+C2*(∫ l in Ioi lambda0, l^(delta-1-sigma/(1+sigma))) ∧
        C1+C2*(∫ l in Ioi lambda0, l^(delta-1-sigma/(1+sigma))) ≤ C3 := by
  let mu : Measure (PParabolic.Space n) := volume.restrict (PParabolic.euclideanBall 2)
  let d : ℝ := sigma/(2+2*sigma)
  let a : ℝ := sigma/(1+sigma)
  let A : ℝ := 1+8*((8 : ℝ)^(1/sigma))^(1+sigma)
  have hd : 0 < d := by dsimp [d]; positivity
  have hda : d < a := by
    dsimp [d,a]
    rw [div_lt_div_iff₀ (by positivity : 0 < 2+2*sigma) (by positivity : 0 < 1+sigma)]
    nlinarith [sq_nonneg sigma]
  have hA : 0 < A := by dsimp [A]; positivity
  have hvol : 0 < (volume (PParabolic.euclideanBall (n := n) 2)).toReal :=
    ENNReal.toReal_pos (PParabolic.Regularity.LocalEnergy.Moser.volume_euclideanBall_pos (by norm_num)).ne'
      (PParabolic.Regularity.Internal.LocalEnergy.Moser.volume_euclideanBall_lt_top 2).ne
  have hvolfin : volume (PParabolic.euclideanBall (n := n) 2) ≠ (∞ : ℝ≥0∞) :=
    (PParabolic.Regularity.Internal.LocalEnergy.Moser.volume_euclideanBall_lt_top 2).ne
  obtain ⟨Ctail,hCtail,hmoment⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_tail_small_moment n p sigma hsigma
  let C1 : ℝ := A^d*(volume (PParabolic.euclideanBall (n := n) 2)).toReal
  let C2 : ℝ := d*Ctail*(volume (PParabolic.euclideanBall (n := n) 2)).toReal
  let Itail : ℝ := ∫ l in Ioi A, l^(d-1-a)
  let C3 : ℝ := C1+C2*Itail+1
  have hC1 : 0 < C1 := by dsimp [C1]; positivity
  have hC2 : 0 < C2 := by dsimp [C2]; positivity
  have hpowInt : IntegrableOn (fun l : ℝ => l^(d-1-a)) (Ioi A) :=
    integrableOn_Ioi_rpow_of_lt (by linarith only [hda] : d-1-a < -1) hA
  have hItail : 0 ≤ Itail := by
    dsimp only [Itail]
    exact integral_nonneg_of_ae (ae_restrict_mem measurableSet_Ioi |>.mono fun l hl =>
      Real.rpow_nonneg (le_of_lt (lt_trans hA hl)) _)
  have hC3 : 0 < C3 := by dsimp [C3]; positivity
  have htailInt : IntegrableOn (fun l : ℝ => l^(d-1-a)) (Ioi A) := hpowInt
  refine ⟨C1,C2,C3,hC1,hC2,hC3,?_⟩
  intro u hmeas htail
  have htail' : ∀ k : ℝ, (8:ℝ)^(1/sigma) ≤ k →
      ∀ᵐ t ∂volume.restrict (Ioo 0 (2^p)),
        volume {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall 2 ∧ 8*k^(1+sigma) < u (x,t)} ≤
          ENNReal.ofReal (8*k^(-sigma))*volume (PParabolic.euclideanBall (n := n) 2) := by
    simpa only [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldTail] using htail
  have hM := hmoment u hmeas htail'
  filter_upwards [hmeas,hM] with t hmeas_t ht
  rcases ht with ⟨hshift,hInt,hLayer,hBound⟩
  let f : PParabolic.Space n → ℝ := fun x => u (x,t)+1
  have hfm : AEMeasurable f mu := by
    dsimp only [f,mu]
    exact hmeas_t.1.aemeasurable.add_const 1
  have hfn : ∀ᵐ x ∂mu, 0 ≤ f x := by
    dsimp only [f,mu]
    filter_upwards [hmeas_t.2] with x hx
    linarith
  have hmu (g : PParabolic.Space n → ℝ) (l : ℝ) :
      mu {x | l < g x} = volume {x | x ∈ PParabolic.euclideanBall 2 ∧ l < g x} := by
    dsimp only [mu]
    rw [Measure.restrict_apply' (PParabolic.Analysis.isOpen_euclideanBall (n := n) 2).measurableSet]
    congr 1
    ext x
    exact and_comm
  let tail : ℝ → ℝ := fun l =>
    (volume {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall 2 ∧ l < f x}).toReal
  have htailV (l : ℝ) : 0 ≤ tail l ∧ tail l ≤ (volume (PParabolic.euclideanBall (n := n) 2)).toReal := by
    have hsub : {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall 2 ∧ l < f x} ⊆ PParabolic.euclideanBall 2 := fun _ hx => hx.1
    have hfin : volume {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall 2 ∧ l < f x} < (∞:ℝ≥0∞) :=
      (measure_mono hsub).trans_lt (PParabolic.Regularity.Internal.LocalEnergy.Moser.volume_euclideanBall_lt_top 2)
    constructor
    · exact ENNReal.toReal_nonneg
    · exact ENNReal.toReal_mono hvolfin (measure_mono hsub)
  have htailMeas : Measurable tail := by
    dsimp only [tail]
    have hanti : Antitone (fun l : ℝ =>
        volume {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall 2 ∧ l < f x}) := by
      intro l1 l2 h
      apply measure_mono
      intro x hx
      exact ⟨hx.1,lt_of_le_of_lt h hx.2⟩
    exact Measurable.ennreal_toReal hanti.measurable
  have htailReal (l : ℝ) (hl : A ≤ l) :
      tail l ≤ Ctail*l^(-a)*(volume (PParabolic.euclideanBall (n := n) 2)).toReal := by
    have hsource := hshift l hl
    have hsource' : volume {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall 2 ∧ l < f x} ≤
        ENNReal.ofReal (Ctail*l^(-a))*volume (PParabolic.euclideanBall (n := n) 2) := by
      simpa only [a, neg_div] using hsource
    have hrhsfin : ENNReal.ofReal (Ctail*l^(-a)) *
        volume (PParabolic.euclideanBall (n := n) 2) ≠ (∞ : ℝ≥0∞) :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvolfin
    have hcoef : 0 ≤ Ctail*l^(-a) := mul_nonneg hCtail.le (Real.rpow_nonneg (le_of_lt (by linarith [hA,hl])) _)
    have h := ENNReal.toReal_mono hrhsfin hsource'
    simpa only [tail,ENNReal.toReal_mul,ENNReal.toReal_ofReal hcoef] using h
  let g : ℝ → ℝ := fun l => if l ≤ A then d*l^(d-1)*(volume (PParabolic.euclideanBall (n := n) 2)).toReal
    else d*Ctail*l^(d-1-a)*(volume (PParabolic.euclideanBall (n := n) 2)).toReal
  have hg : IntegrableOn g (Ioi 0) := by
    simpa only [g] using
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.integrable_moment_majorant d a A Ctail (volume (PParabolic.euclideanBall (n := n) 2)).toReal
        hd hda hA)
  let integrand : ℝ → ℝ := fun l => d*l^(d-1)*tail l
  have hintMeas : AEStronglyMeasurable integrand (volume.restrict (Ioi 0)) := by
    dsimp only [integrand]
    measurability
  have hdom : ∀ᵐ l ∂volume.restrict (Ioi 0), ‖integrand l‖ ≤ g l := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with l hl
    have hlpos : 0 < l := hl
    have hpw : 0 ≤ l^(d-1) := Real.rpow_nonneg hlpos.le _
    have hfactor : 0 ≤ d*l^(d-1) := mul_nonneg hd.le hpw
    have hInt0 : 0 ≤ integrand l := mul_nonneg hfactor (htailV l).1
    have hG0 : 0 ≤ g l := by dsimp [g]; split_ifs <;> positivity
    rw [Real.norm_of_nonneg hInt0]
    by_cases hLA : l ≤ A
    · change d*l^(d-1)*tail l ≤ if l ≤ A then _ else _
      rw [if_pos hLA]
      exact mul_le_mul_of_nonneg_left (htailV l).2 hfactor
    · change d*l^(d-1)*tail l ≤ if l ≤ A then _ else _
      rw [if_neg hLA]
      have ht := htailReal l (le_of_not_ge hLA)
      have hpow : l^(d-1)*l^(-a) = l^(d-1-a) := by
        calc
          _ = l^((d-1)+(-a)) := (Real.rpow_add hlpos (d-1) (-a)).symm
          _ = _ := by rfl
      calc
        d*l^(d-1)*tail l ≤ d*l^(d-1)*(Ctail*l^(-a)*(volume (PParabolic.euclideanBall (n := n) 2)).toReal) :=
          mul_le_mul_of_nonneg_left ht hfactor
        _ = d*Ctail*(l^(d-1)*l^(-a))*(volume (PParabolic.euclideanBall (n := n) 2)).toReal := by ring
        _ = d*Ctail*l^(d-1-a)*(volume (PParabolic.euclideanBall (n := n) 2)).toReal := by rw [hpow]
  have hint : Integrable integrand (volume.restrict (Ioi 0)) := hg.mono' hintMeas hdom
  have hbaseInt : Integrable (fun l : ℝ => l^(d-1)*tail l) (volume.restrict (Ioi 0)) := by
    have h := hint.const_mul d⁻¹
    convert h using 1; ext l; dsimp only [integrand]; field_simp [ne_of_gt hd]
  have hLayerReal :
      (∫ x in PParabolic.euclideanBall (n := n) 2, f x^d) =
        d*(∫ l in Ioi (0:ℝ), l^(d-1)*tail l) := by
    have hnonpow : ∀ᵐ x ∂mu, 0 ≤ f x^d := hfn.mono (fun x hx => Real.rpow_nonneg hx d)
    have hleft := ofReal_integral_eq_lintegral_ofReal hInt hnonpow
    have hright := ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_mem measurableSet_Ioi |>.mono fun l hl =>
        mul_nonneg (mul_nonneg hd.le (Real.rpow_nonneg hl.le _)) (htailV l).1)
    have hLC := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.lintegral_positive_moment mu f d hd hfm hfn
    have hLC' : (∫⁻ x, ENNReal.ofReal (f x^d) ∂mu) =
        ∫⁻ l in Ioi (0:ℝ), ENNReal.ofReal (d*l^(d-1)*tail l) := by
      rw [hLC]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with l hl
      rw [hmu f l]
      have hsubset :
          {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall 2 ∧ l < f x} ⊆
            PParabolic.euclideanBall 2 := fun _ hx => hx.1
      have hsetfin : volume {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall 2 ∧ l < f x} < (∞:ℝ≥0∞) :=
        (measure_mono hsubset).trans_lt
          (PParabolic.Regularity.Internal.LocalEnergy.Moser.volume_euclideanBall_lt_top 2)
      have hcoef : 0 ≤ d*l^(d-1) := mul_nonneg hd.le (Real.rpow_nonneg hl.le _)
      rw [← ENNReal.ofReal_toReal (ne_of_lt hsetfin), ← ENNReal.ofReal_mul hcoef]
    have hEq : ENNReal.ofReal (∫ x in PParabolic.euclideanBall (n := n) 2, f x^d) =
        ENNReal.ofReal (∫ l in Ioi (0:ℝ), d*l^(d-1)*tail l) := by
      calc
        _ = ∫⁻ x, ENNReal.ofReal (f x^d) ∂mu := hleft
        _ = ∫⁻ l in Ioi (0:ℝ), ENNReal.ofReal (d*l^(d-1)*tail l) := hLC'
        _ = _ := hright.symm
    have hnon1 : 0 ≤ ∫ x in PParabolic.euclideanBall (n := n) 2, f x^d := integral_nonneg_of_ae hnonpow
    have hnon2 : 0 ≤ ∫ l in Ioi (0:ℝ), d*l^(d-1)*tail l :=
      integral_nonneg_of_ae (ae_restrict_mem measurableSet_Ioi |>.mono fun l hl =>
        mul_nonneg (mul_nonneg hd.le (Real.rpow_nonneg hl.le _)) (htailV l).1)
    have hreal := ENNReal.ofReal_eq_ofReal_iff hnon1 hnon2 |>.mp hEq
    have hAssoc : ∫ l in Ioi (0:ℝ), d*l^(d-1)*tail l =
        ∫ l in Ioi (0:ℝ), d*(l^(d-1)*tail l) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun l => by ring)
    rw [hAssoc,integral_const_mul] at hreal
    simpa only [f,mu,d] using hreal
  have hsplit :
      (∫ l in Ioi (0:ℝ), l^(d-1)*tail l) =
        (∫ l in Ioc (0:ℝ) A, l^(d-1)*tail l) +
        (∫ l in Ioi A, l^(d-1)*tail l) := by
    have hleft : IntegrableOn (fun l : ℝ => l^(d-1)*tail l) (Ioc (0:ℝ) A) :=
      IntegrableOn.mono_set hbaseInt Ioc_subset_Ioi_self
    have hright : IntegrableOn (fun l : ℝ => l^(d-1)*tail l) (Ioi A) :=
      IntegrableOn.mono_set hbaseInt (Ioi_subset_Ioi hA.le)
    rw [← Ioc_union_Ioi_eq_Ioi hA.le,
      setIntegral_union (by simp : Disjoint (Ioc (0:ℝ) A) (Ioi A)) measurableSet_Ioi hleft hright]
  have hLow : ∫ l in Ioc (0:ℝ) A, l^(d-1)*tail l ≤ A^d/d*(volume (PParabolic.euclideanBall (n := n) 2)).toReal := by
    have hip : IntervalIntegrable (fun l : ℝ => l^(d-1)) volume 0 A :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < d-1)
    have hpint : IntegrableOn (fun l : ℝ => l^(d-1)) (Ioc (0:ℝ) A) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hA.le).mp hip
    have hleft : IntegrableOn (fun l : ℝ => l^(d-1)*tail l) (Ioc (0:ℝ) A) :=
      IntegrableOn.mono_set hbaseInt Ioc_subset_Ioi_self
    have hright : IntegrableOn (fun l : ℝ => l^(d-1)*(volume (PParabolic.euclideanBall (n := n) 2)).toReal)
        (Ioc (0:ℝ) A) := hpint.mul_const _
    have hmono := setIntegral_mono_on hleft hright measurableSet_Ioc (fun l hl =>
      mul_le_mul_of_nonneg_left (htailV l).2 (Real.rpow_nonneg (le_of_lt hl.1) _))
    have hpowval : ∫ l in Ioc (0:ℝ) A, l^(d-1) = A^d/d := by
      rw [← intervalIntegral.integral_of_le hA.le,
        integral_rpow (Or.inl (by linarith : -1 < d-1))]
      rw [Real.zero_rpow (by linarith : d-1+1 ≠ 0),sub_zero]
      rw [show d-1+1 = d by ring]
    rw [integral_mul_const] at hmono
    rw [hpowval] at hmono
    nlinarith
  have hHigh : ∫ l in Ioi A, l^(d-1)*tail l ≤
      Ctail*(volume (PParabolic.euclideanBall (n := n) 2)).toReal*(∫ l in Ioi A, l^(d-1-a)) := by
    have hleft : IntegrableOn (fun l : ℝ => l^(d-1)*tail l) (Ioi A) :=
      IntegrableOn.mono_set hbaseInt (Ioi_subset_Ioi hA.le)
    have hpow : IntegrableOn (fun l : ℝ => l^(d-1-a)) (Ioi A) := hpowInt
    have hright : IntegrableOn (fun l : ℝ =>
        Ctail*(volume (PParabolic.euclideanBall (n := n) 2)).toReal*l^(d-1-a)) (Ioi A) :=
      hpow.const_mul _
    have hmono := setIntegral_mono_on hleft hright measurableSet_Ioi (fun l hl => by
      have hlpos : 0 < l := lt_trans hA hl
      have ht := htailReal l hl.le
      have hpw : 0 ≤ l^(d-1) := Real.rpow_nonneg hlpos.le _
      have hpow : l^(d-1)*l^(-a) = l^(d-1-a) := by
        calc
          _ = l^((d-1)+(-a)) := (Real.rpow_add hlpos (d-1) (-a)).symm
          _ = _ := by rfl
      calc
        l^(d-1)*tail l ≤ l^(d-1)*(Ctail*l^(-a)*(volume (PParabolic.euclideanBall (n := n) 2)).toReal) :=
          mul_le_mul_of_nonneg_left ht hpw
        _ = Ctail*(volume (PParabolic.euclideanBall (n := n) 2)).toReal*l^(d-1-a) := by
          calc
            _ = Ctail*(volume (PParabolic.euclideanBall (n := n) 2)).toReal*(l^(d-1)*l^(-a)) := by ring
            _ = _ := by rw [hpow])
    rw [integral_const_mul] at hmono
    simpa only [mul_comm Ctail] using hmono
  refine ⟨hInt,?_,?_,?_,?_⟩
  · change Integrable (fun l : ℝ => l^(d-1)*tail l) (volume.restrict (Ioi 0))
    exact hbaseInt
  · simpa only [f,tail] using hLayerReal
  · -- use split estimates and multiply by d
    have hLow' : d*(∫ l in Ioc (0:ℝ) A, l^(d-1)*tail l) ≤
        A^d*(volume (PParabolic.euclideanBall (n := n) 2)).toReal := by
      calc
        _ ≤ d*(A^d/d*(volume (PParabolic.euclideanBall (n := n) 2)).toReal) := mul_le_mul_of_nonneg_left hLow hd.le
        _ = _ := by field_simp [ne_of_gt hd]
    have hHigh' : d*(∫ l in Ioi A, l^(d-1)*tail l) ≤
        d*Ctail*(volume (PParabolic.euclideanBall (n := n) 2)).toReal*(∫ l in Ioi A, l^(d-1-a)) := by
      calc
        _ ≤ d*(Ctail*(volume (PParabolic.euclideanBall (n := n) 2)).toReal*(∫ l in Ioi A, l^(d-1-a))) :=
          mul_le_mul_of_nonneg_left hHigh hd.le
        _ = _ := by ring
    rw [hLayerReal,hsplit]
    have h := add_le_add hLow' hHigh'
    have hring : d*((∫ l in Ioc (0:ℝ) A, l^(d-1)*tail l) +
        (∫ l in Ioi A, l^(d-1)*tail l)) =
        d*(∫ l in Ioc (0:ℝ) A, l^(d-1)*tail l) +
        d*(∫ l in Ioi A, l^(d-1)*tail l) := by ring
    rw [← hring] at h
    dsimp only [C1,C2]
    nlinarith
  · dsimp only [C1,C2,C3,Itail]
    nlinarith [hItail]

end Wiener.LocalEnergy.Degenerate
