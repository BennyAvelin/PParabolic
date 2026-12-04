/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.DifferenceSmoothing.L2Decay
public import PParabolic.Boundary.Necessity.DifferenceSmoothing.L2Linfty
public import PParabolic.Regularity.Degenerate.ReplacementFlux.RawReplacement
public import PParabolic.Regularity.Singular.Lower.PastRepresentative
public import PParabolic.Regularity.Moser.Cutoff.Dyadic
public import PParabolic.Comparison.DifferenceEnergy.TimeGraph
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology BigOperators
namespace Wiener.Necessity

private theorem exists_dyadic_time_band {b T t : ℝ} (_hbt : b < T)
    (hbt' : b < t) (htT : t < T) :
    ∃ k : ℕ, b+(T-b)/(2:ℝ)^(k+1) < t ∧ t ≤ b+(T-b)/(2:ℝ)^k := by
  let d : ℝ := t-b
  let Δ : ℝ := T-b
  let q : ℝ := Δ/d
  have hd : 0 < d := by dsimp [d]; linarith
  have hΔ : 0 < Δ := by dsimp [Δ]; linarith
  have hq : 1 < q := by
    dsimp [q]
    exact (one_lt_div hd).2 (by dsimp [d,Δ]; linarith)
  obtain ⟨N,hN⟩ := exists_nat_gt q
  have hpow : (N:ℝ) < (2:ℝ)^N := by exact_mod_cast Nat.lt_two_pow_self
  have hex : ∃ k : ℕ, q < (2:ℝ)^k := ⟨N,hN.trans hpow⟩
  let m : ℕ := Nat.find hex
  have hmSpec : q < (2:ℝ)^m := Nat.find_spec hex
  have hmPos : 0 < m := by
    by_contra h
    have hm0 : m = 0 := by omega
    rw [hm0,pow_zero] at hmSpec
    exact (not_lt_of_ge hq.le) hmSpec
  let k : ℕ := m-1
  have hprev : ¬ q < (2:ℝ)^k := by
    apply Nat.find_min hex
    dsimp [k,m]
    omega
  have hnext : k+1=m := by dsimp [k]; omega
  have hpowHi : q < (2:ℝ)^(k+1) := by simpa [hnext] using hmSpec
  have hpowLo : (2:ℝ)^k ≤ q := le_of_not_gt hprev
  have hbaseLo : d ≤ Δ/(2:ℝ)^k := by
    apply (le_div_iff₀ (by positivity : 0 < (2:ℝ)^k)).2
    have hh := (le_div_iff₀ hd).mp (by simpa [q] using hpowLo)
    nlinarith only [hh]
  have hbaseHi : Δ/(2:ℝ)^(k+1) < d := by
    apply (div_lt_iff₀ (by positivity : 0 < (2:ℝ)^(k+1))).2
    have hh := (div_lt_iff₀ hd).mp (by simpa [q] using hpowHi)
    nlinarith only [hh]
  refine ⟨k, ?_, ?_⟩
  · have hh := hbaseHi
    dsimp [d,Δ] at hh
    linarith
  · have hh := hbaseLo
    dsimp [d,Δ] at hh
    linarith

private theorem compose_l2_linf_time_bounds {n : ℕ} (p : PParabolic.Exponent)
    (hn : 2 ≤ n) (hp : 2 < p.val)
    {b s t M C2 Cinf Y L X : ℝ}
    (hM : 0 ≤ M) (hC2 : 0 < C2) (hCinf : 0 < Cinf)
    (hbs : b < s) (hst : s < t)
    (hsGap : (t-b)/16 ≤ s-b) (htGap : (t-b)/16 ≤ t-s)
    (hY : Y ≤ C2*M^(1+p.val/((n:ℝ)*(p.val-2)+p.val)) *
      (s-b)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val)))
    (hYeq : Y = L^2) (hL : 0 ≤ L)
    (hX : X ≤ Cinf*(t-s)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+2*p.val))*
      L^(2*p.val/((n:ℝ)*(p.val-2)+2*p.val))) :
    X ≤ (Cinf*C2^(p.val/((n:ℝ)*(p.val-2)+2*p.val))*
      ((16:ℝ)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+2*p.val)))⁻¹*
      ((16:ℝ)^(-((n:ℝ)/((n:ℝ)*(p.val-2)+p.val))*
        (p.val/((n:ℝ)*(p.val-2)+2*p.val))))⁻¹) *
      M^(p.val/((n:ℝ)*(p.val-2)+p.val))*(t-b)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val)) := by
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hsourceLam : 0 < (n:ℝ)*(p.val-2)+p.val :=
    add_pos (mul_pos hn0 (sub_pos.mpr hp)) p.pos
  let lam : ℝ := (n:ℝ)*(p.val-2)+p.val
  let den : ℝ := (n:ℝ)*(p.val-2)+2*p.val
  let q : ℝ := p.val/den
  let alpha : ℝ := (n:ℝ)/den
  let delta : ℝ := (n:ℝ)/lam
  have hlam : 0 < lam := by dsimp [lam]; exact hsourceLam
  have hden : 0 < den := by dsimp [den]; positivity
  have hq : 0 < q := by dsimp [q]; exact div_pos p.pos hden
  have halpha : 0 < alpha := by dsimp [alpha]; exact div_pos hn0 hden
  have hdelta : 0 < delta := by dsimp [delta]; exact div_pos hn0 hlam
  have hlam0 : -(n:ℝ)*2+(n:ℝ)*p.val+p.val ≠ 0 := by
    have hpos : 0 < (n:ℝ)*(p.val-2)+p.val := hsourceLam
    have heq : (n:ℝ)*(p.val-2)+p.val =
        -(n:ℝ)*2+(n:ℝ)*p.val+p.val := by ring
    rw [← heq]
    exact ne_of_gt hpos
  have hden0 : -(n:ℝ)*2+(n:ℝ)*p.val+p.val*2 ≠ 0 := by
    have hpos : 0 < (n:ℝ)*(p.val-2)+2*p.val := by
      exact add_pos (mul_pos hn0 (sub_pos.mpr hp)) (mul_pos (by norm_num) p.pos)
    have heq : (n:ℝ)*(p.val-2)+2*p.val =
        -(n:ℝ)*2+(n:ℝ)*p.val+p.val*2 := by ring
    rw [← heq]
    exact ne_of_gt hpos
  have hqM : (1+p.val/lam)*q = p.val/lam := by
    dsimp [q,den,lam]
    field_simp [hden0,hlam0]
    calc
      _ = (-(n:ℝ)*2+(n:ℝ)*p.val+p.val*2) *
          (-(n:ℝ)*2+(n:ℝ)*p.val+p.val*2)⁻¹ := by ring
      _ = 1 := mul_inv_cancel₀ hden0
  have hqTime : -alpha+(-delta)*q = -delta := by
    dsimp [q,alpha,delta,den,lam]
    field_simp [hden0,hlam0]
    calc
      _ = -((-(n:ℝ)*2+(n:ℝ)*p.val+p.val*2) *
          (-(n:ℝ)*2+(n:ℝ)*p.val+p.val*2)⁻¹) := by ring
      _ = -1 := by rw [mul_inv_cancel₀ hden0]
  have htpos : 0 < t-b := by linarith
  have hsp : 0 < s-b := by linarith
  have hgap1 : 0 < (t-b)/16 := by positivity
  have htime1 : (t-s)^(-alpha) ≤ ((t-b)/16)^(-alpha) :=
    Real.rpow_le_rpow_of_nonpos hgap1 htGap (by linarith [halpha])
  have htime1' : ((t-b)/16)^(-alpha) =
      ((16:ℝ)^(-alpha))⁻¹*(t-b)^(-alpha) := by
    rw [Real.div_rpow htpos.le (by norm_num : (0:ℝ) ≤ 16)]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 16) _)]
  have htime2 : (s-b)^(-delta*q) ≤ ((t-b)/16)^(-delta*q) := by
    apply Real.rpow_le_rpow_of_nonpos hgap1 hsGap
    have hqdelta : 0 ≤ delta*q := (mul_nonneg hdelta.le hq.le)
    linarith
  have htime2' : ((t-b)/16)^(-delta*q) =
      ((16:ℝ)^(-delta*q))⁻¹*(t-b)^(-delta*q) := by
    rw [Real.div_rpow htpos.le (by norm_num : (0:ℝ) ≤ 16)]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 16) _)]
  have hA : 0 ≤ C2*M^(1+p.val/lam)*(s-b)^(-delta) := by
    exact mul_nonneg (mul_nonneg hC2.le (Real.rpow_nonneg hM _))
      (Real.rpow_nonneg hsp.le _)
  have hYnonneg : 0 ≤ Y := by rw [hYeq]; positivity
  have hLpow : L^(2*p.val/den) = (L^2)^q := by
    calc
      L^(2*p.val/den) = L^((2:ℝ)*q) := by
        congr 1
        dsimp [q,den]
        ring
      _ = (L^2)^q := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hL]
        norm_num
  have hLpowy : L^(2*p.val/den) ≤
      (C2*M^(1+p.val/lam)*(s-b)^(-delta))^q := by
    rw [hLpow,← hYeq]
    have hY' : Y ≤ C2*M^(1+p.val/lam)*(s-b)^(-delta) := by
      dsimp only [delta, lam]
      rw [← neg_div]
      exact hY
    exact Real.rpow_le_rpow hYnonneg hY' hq.le
  have hfactor : (C2*M^(1+p.val/lam)*(s-b)^(-delta))^q =
      C2^q*M^((1+p.val/lam)*q)*(s-b)^((-delta)*q) := by
    rw [show C2*M^(1+p.val/lam)*(s-b)^(-delta) =
      C2*(M^(1+p.val/lam)*(s-b)^(-delta)) by ring]
    rw [Real.mul_rpow hC2.le
      (mul_nonneg (Real.rpow_nonneg hM _) (Real.rpow_nonneg hsp.le _))]
    rw [Real.mul_rpow (Real.rpow_nonneg hM _) (Real.rpow_nonneg hsp.le _)]
    rw [← Real.rpow_mul hM,← Real.rpow_mul hsp.le]
    ring_nf
  have htsnonneg : 0 ≤ (t-s)^(-alpha) :=
    Real.rpow_nonneg (by linarith : 0 ≤ t-s) _
  have hX' : X ≤ Cinf*(t-s)^(-alpha)*L^(2*p.val/den) := by
    dsimp only [alpha, den]
    rw [← neg_div]
    exact hX
  have hcombine : X ≤ Cinf*(t-s)^(-alpha)*
      (C2*M^(1+p.val/lam)*(s-b)^(-delta))^q := by
    exact hX'.trans (mul_le_mul_of_nonneg_left hLpowy
      (mul_nonneg hCinf.le htsnonneg))
  rw [hfactor,hqM] at hcombine
  have hfinalTime : (t-s)^(-alpha)*(s-b)^(-delta*q) ≤
      (((16:ℝ)^(-alpha))⁻¹*((16:ℝ)^(-delta*q))⁻¹)*(t-b)^(-delta) := by
    calc
      _ ≤ ((t-b)/16)^(-alpha)*((t-b)/16)^(-delta*q) :=
        mul_le_mul htime1 htime2 (Real.rpow_nonneg hsp.le _)
          (Real.rpow_nonneg hgap1.le _)
      _ = (((16:ℝ)^(-alpha))⁻¹*((16:ℝ)^(-delta*q))⁻¹)*
          (t-b)^(-alpha)*(t-b)^(-delta*q) := by rw [htime1',htime2']; ring
      _ = (((16:ℝ)^(-alpha))⁻¹*((16:ℝ)^(-delta*q))⁻¹)*(t-b)^(-delta) := by
        let c := ((16:ℝ)^(-alpha))⁻¹*((16:ℝ)^(-delta*q))⁻¹
        have hp := Real.rpow_add htpos (-alpha) (-delta*q)
        calc
          _ = c*((t-b)^(-alpha)*(t-b)^(-delta*q)) := by dsimp [c]; ring
          _ = c*(t-b)^(-alpha+(-delta*q)) := by rw [← hp]
          _ = c*(t-b)^(-delta) := by congr 2
  have hMnonneg : 0 ≤ M^(p.val/lam) := Real.rpow_nonneg hM _
  have htimeNonneg : 0 ≤ (t-b)^(-delta) := Real.rpow_nonneg htpos.le _
  have hcoeff : 0 ≤ Cinf*C2^q*M^(p.val/lam) :=
    mul_nonneg (mul_nonneg hCinf.le (Real.rpow_nonneg hC2.le _)) hMnonneg
  calc
    X ≤ (Cinf*C2^q*M^(p.val/lam))*((t-s)^(-alpha)*(s-b)^(-delta*q)) := by
      calc
        X ≤ Cinf*(t-s)^(-alpha)*(C2^q*M^(p.val/lam)*(s-b)^(-delta*q)) := hcombine
        _ = _ := by ring
    _ ≤ (Cinf*C2^q*M^(p.val/lam))*
        (((16:ℝ)^(-alpha))⁻¹*((16:ℝ)^(-delta*q))⁻¹)*(t-b)^(-delta) := by
      calc
        _ ≤ (Cinf*C2^q*M^(p.val/lam))*
            ((((16:ℝ)^(-alpha))⁻¹*((16:ℝ)^(-delta*q))⁻¹)*(t-b)^(-delta)) :=
          mul_le_mul_of_nonneg_left hfinalTime hcoeff
        _ = _ := by ring
    _ = (Cinf*C2^q*((16:ℝ)^(-alpha))⁻¹*((16:ℝ)^(-delta*q))⁻¹)*
        M^(p.val/lam)*(t-b)^(-delta) := by ring_nf
    _ = _ := by
      simp [q,alpha,delta,lam,den]
      ring_nf

/-- A continuous additive error passes through the literal past essential
lower limits when both representatives are fixed by those limits. -/
private theorem past_lower_difference_continuous_bound
    {n : ℕ} (O : Set (PParabolic.Space n × ℝ)) (hO : IsOpen O)
    (u v g : PParabolic.Space n × ℝ → ℝ) (z : O)
    (hAE : (fun y => v y-u y) ≤ᵐ[volume.restrict O] g)
    (hg : ContinuousOn g O)
    (hU : PParabolic.pastEssLiminf O u z = (u z.val : EReal))
    (hV : PParabolic.pastEssLiminf O v z = (v z.val : EReal)) :
    v z.val ≤ u z.val + g z.val := by
  by_contra hnot
  have hbad : u z.val + g z.val < v z.val := lt_of_not_ge hnot
  let ε : ℝ := (v z.val-(u z.val+g z.val))/4
  let c : ℝ := u z.val+g z.val+2*ε
  let m : ℝ := c-g z.val-ε
  have hε : 0 < ε := by dsimp [ε]; linarith
  have huc : u z.val+g z.val < c := by dsimp [c]; linarith
  have hcv : c < v z.val := by dsimp [c,ε]; linarith
  have hmu : u z.val < m := by dsimp [m,c,ε]; linarith
  have hSupV : (c : EReal) <
      PParabolic.pastEssLiminf O v z := by
    rw [hV]
    exact EReal.coe_lt_coe_iff.mpr hcv
  obtain ⟨s, hSupV⟩ := (lt_iSup_iff).mp hSupV
  obtain ⟨hs, hEssV⟩ := (lt_iSup_iff).mp hSupV
  obtain ⟨sopen, hsopen, hSopen, hzS⟩ := mem_nhds_iff.mp hs
  have hcont : ContinuousAt g z.val :=
    (hg z z.property).continuousAt (hO.mem_nhds z.property)
  have hloc : {y | g y < g z.val+ε} ∈ 𝓝 z.val :=
    hcont (gt_mem_nhds (by linarith))
  obtain ⟨o, hoSub, hOopen, hzo⟩ := mem_nhds_iff.mp hloc
  let N : Set (PParabolic.Space n × ℝ) := sopen ∩ o
  let S : Set (PParabolic.Space n × ℝ) := N ∩ {y | y.2 < z.val.2}
  have hN : N ∈ 𝓝 z.val := inter_mem (hSopen.mem_nhds hzS) (hOopen.mem_nhds hzo)
  have hSopen' : IsOpen S :=
    (hSopen.inter hOopen).inter (isOpen_lt continuous_snd continuous_const)
  have hSsub : S ⊆ s ∩ {y | y.2 < z.val.2} := by
    intro y hy
    exact ⟨hsopen hy.1.1, hy.2⟩
  have hEssVSup := hEssV
  rw [essInf_eq_sSup] at hEssVSup
  obtain ⟨a, ha, hca⟩ := (lt_sSup_iff).mp hEssVSup
  change ((volume.restrict O).restrict (s ∩ {y | y.2 < z.val.2}))
      {y | (v y : EReal) < a} = 0 at ha
  have hfloorV : ∀ᵐ y ∂((volume.restrict O).restrict
      (s ∩ {y | y.2 < z.val.2})), (a : EReal) ≤ (v y : EReal) := by
    rw [ae_iff]
    simpa only [not_le] using ha
  have hfloorV' : ∀ᵐ y ∂((volume.restrict O).restrict S),
      (a : EReal) ≤ (v y : EReal) :=
    ae_restrict_of_ae_restrict_of_subset hSsub hfloorV
  have hEssV' : (c : EReal) <
      essInf (fun y => (v y : EReal)) ((volume.restrict O).restrict S) := by
    exact lt_of_lt_of_le hca (le_essInf_of_ae_le _ hfloorV')
  have hVae : ∀ᵐ y ∂((volume.restrict O).restrict S),
      (c : EReal) < (v y : EReal) :=
    hfloorV'.mono fun _ hy => hca.trans_le hy
  have hAE' : ∀ᵐ y ∂((volume.restrict O).restrict S), v y-u y ≤ g y :=
    ae_restrict_of_ae hAE
  have hGae : ∀ᵐ y ∂((volume.restrict O).restrict S), g y < g z.val+ε := by
    filter_upwards [ae_restrict_mem hSopen'.measurableSet] with y hy
    exact hoSub hy.1.2
  have hfloor : ∀ᵐ y ∂((volume.restrict O).restrict S), m ≤ u y := by
    filter_upwards [hVae,hAE',hGae] with y hyV hyAE hyG
    have hyV' : c < v y := EReal.coe_lt_coe_iff.mp hyV
    dsimp [m]
    linarith
  have hEssU : (m : EReal) ≤ essInf (fun y => (u y : EReal))
      ((volume.restrict O).restrict S) :=
    le_essInf_of_ae_le _ (hfloor.mono fun _ hy => EReal.coe_le_coe_iff.mpr hy)
  have hEssToPast : essInf (fun y => (u y : EReal))
      ((volume.restrict O).restrict S) ≤
        PParabolic.pastEssLiminf O u z := by
    dsimp [PParabolic.pastEssLiminf]
    exact le_iSup_of_le N (le_iSup_of_le hN le_rfl)
  have hmuPast : (m : EReal) ≤
      PParabolic.pastEssLiminf O u z := hEssU.trans hEssToPast
  rw [hU] at hmuPast
  have hmuReal : m ≤ u z.val := EReal.coe_le_coe_iff.mp hmuPast
  exact (not_le_of_gt hmu) hmuReal


private theorem dyadic_band_start_geometry {b T s t : ℝ} (hbt : b < T)
    (k : ℕ) (hs : s ∈ Set.Ioo
      (PParabolic.Regularity.Internal.LocalEnergy.Moser.dyadicRadius b T (k+3))
      (PParabolic.Regularity.Internal.LocalEnergy.Moser.dyadicRadius b T (k+2)))
    (ht : t ∈ Set.Ioc
      (PParabolic.Regularity.Internal.LocalEnergy.Moser.dyadicRadius b T (k+1))
      (PParabolic.Regularity.Internal.LocalEnergy.Moser.dyadicRadius b T k)) (htT : t < T) :
    b < s ∧ s < t ∧ (t-b)/16 ≤ s-b ∧ (t-b)/16 ≤ t-s ∧ t < T := by
  let r := PParabolic.Regularity.Internal.LocalEnergy.Moser.dyadicRadius b T
  let d := fun j : ℕ => (T-b)/(2:ℝ)^j
  change s ∈ Set.Ioo (r (k+3)) (r (k+2)) at hs
  change t ∈ Set.Ioc (r (k+1)) (r k) at ht
  have hr (j : ℕ) : r j = b+d j := by rfl
  have hhalf (j : ℕ) : d (j+1) = d j/2 := by
    dsimp [d]
    rw [pow_succ]
    have hp : (2:ℝ)^j ≠ 0 := (pow_pos (by norm_num) j).ne'
    field_simp [hp]
  have htwo : d (k+2) = d k/4 := by
    calc
      d (k+2) = d (k+1)/2 := by
        simpa only [show k+2=(k+1)+1 by omega] using hhalf (k+1)
      _ = (d k/2)/2 := by rw [hhalf k]
      _ = d k/4 := by ring
  have hthree : d (k+3) = d k/8 := by
    calc
      d (k+3) = d (k+2)/2 := by
        simpa only [show k+3=(k+2)+1 by omega] using hhalf (k+2)
      _ = (d k/4)/2 := by rw [htwo]
      _ = d k/8 := by ring
  have hrstep (j : ℕ) : r (j+1) < r j := by
    dsimp [r]
    exact PParabolic.Regularity.Internal.LocalEnergy.Moser.dyadicRadius_succ_lt hbt j
  have hsmall : 0 < d (k+3) := by
    dsimp [d]
    positivity
  have hsmall2 : 0 < d (k+2) := by
    dsimp [d]
    positivity
  have hscale3 : d k = 8*d (k+3) := by rw [hthree]; ring
  have hscale2 : d k = 4*d (k+2) := by rw [htwo]; ring
  have hbs : b < s := by
    have hslo := hs.1
    rw [hr (k+3)] at hslo
    linarith [hslo,hsmall]
  have hst : s < t := by
    have hstep := hrstep (k+1)
    rw [show k+2=(k+1)+1 by omega] at hs
    linarith [hs.2,ht.1,hstep]
  have hsGap : (t-b)/16 ≤ s-b := by
    have htu : t-b ≤ d k := by
      have hupper := ht.2
      rw [hr k] at hupper
      linarith
    have hsl : d (k+3) ≤ s-b := by rw [hr (k+3)] at hs; linarith [hs.1]
    rw [hscale3] at htu
    linarith
  have htGap : (t-b)/16 ≤ t-s := by
    have htl : b+d (k+1) < t := by rw [hr (k+1)] at ht; exact ht.1
    have hsu : s < b+d (k+2) := by rw [hr (k+2)] at hs; exact hs.2
    have hstepval : d (k+1)-d (k+2) = d (k+2) := by
      rw [hhalf (k+1)]
      ring
    have htu : t-b ≤ d k := by
      have hupper := ht.2
      rw [hr k] at hupper
      linarith
    rw [hscale2] at htu
    linarith
  exact ⟨hbs,hst,hsGap,htGap,htT⟩

private theorem ae_difference_smoothing_on_dyadic_band
    {n : ℕ} (p : PParabolic.Exponent) (hn : 2 ≤ n) (hp : 2 < p.val)
    (D : Set (PParabolic.Space n)) (b T : ℝ) (hbt : b < T)
    (u v : PParabolic.Space n × ℝ → ℝ)
    (M C2 Cinf : ℝ) (hM : 0 ≤ M) (hC2 : 0 < C2) (hCinf : 0 < Cinf)
    (hDecay : ∀ᵐ s ∂volume.restrict (Ioo b T),
      Integrable (fun x => (v (x,s)-u (x,s))^2) (volume.restrict D) ∧
      (∫ x in D, (v (x,s)-u (x,s))^2) ≤
        C2*M^(1+p.val/((n:ℝ)*(p.val-2)+p.val))*(s-b)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val)))
    (hBand : ∀ᵐ s ∂volume.restrict (Ioo b T),
      ∀ᵐ t ∂volume.restrict (Ioo s T),
      ∀ᵐ x ∂volume.restrict D,
        v (x,t)-u (x,t) ≤ Cinf*(t-s)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+2*p.val)) *
          (eLpNorm (fun x => v (x,s)-u (x,s)) 2 (volume.restrict D)).toReal^
            (2*p.val/((n:ℝ)*(p.val-2)+2*p.val)))
    (hSlice : ∀ᵐ s ∂volume.restrict (Ioo b T),
      MemLp (fun x => v (x,s)-u (x,s)) 2 (volume.restrict D))
    (k : ℕ) :
    ∀ᵐ t ∂volume.restrict ((Set.Ioc
      (PParabolic.Regularity.Internal.LocalEnergy.Moser.dyadicRadius b T (k+1))
      (PParabolic.Regularity.Internal.LocalEnergy.Moser.dyadicRadius b T k)) ∩ Ioo b T),
      ∀ᵐ x ∂volume.restrict D,
        v (x,t)-u (x,t) ≤
          (Cinf*C2^(p.val/((n:ℝ)*(p.val-2)+2*p.val)) *
            ((16:ℝ)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+2*p.val)))⁻¹ *
            ((16:ℝ)^(-((n:ℝ)/((n:ℝ)*(p.val-2)+p.val))*
              (p.val/((n:ℝ)*(p.val-2)+2*p.val))))⁻¹) *
            M^(p.val/((n:ℝ)*(p.val-2)+p.val)) *
            (t-b)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val)) := by
  let E := Set.Ioo (PParabolic.Regularity.Internal.LocalEnergy.Moser.dyadicRadius b T (k+3))
    (PParabolic.Regularity.Internal.LocalEnergy.Moser.dyadicRadius b T (k+2))
  let J := Set.Ioc (PParabolic.Regularity.Internal.LocalEnergy.Moser.dyadicRadius b T (k+1))
    (PParabolic.Regularity.Internal.LocalEnergy.Moser.dyadicRadius b T k) ∩ Ioo b T
  have hEmeas : MeasurableSet E := measurableSet_Ioo
  have hJmeas : MeasurableSet J := measurableSet_Ioc.inter measurableSet_Ioo
  have hEsub : E ⊆ Ioo b T := by
    intro s hs
    constructor
    · exact (PParabolic.Regularity.Internal.LocalEnergy.Moser.lt_dyadicRadius hbt (k+3)).trans hs.1
    · exact hs.2.trans_le (PParabolic.Regularity.Internal.LocalEnergy.Moser.dyadicRadius_le hbt.le (k+2))
  have hJsub (s : ℝ) (hs : s ∈ E) : J ⊆ Ioo s T := by
    intro t ht
    have hstep := PParabolic.Regularity.Internal.LocalEnergy.Moser.dyadicRadius_succ_lt hbt (k+1)
    have hsupper : s < PParabolic.Regularity.Internal.LocalEnergy.Moser.dyadicRadius b T (k+2) := hs.2
    have htIoc := ht.1
    have htTime := ht.2
    have htlower : PParabolic.Regularity.Internal.LocalEnergy.Moser.dyadicRadius b T (k+1) < t := htIoc.1
    have hT : t < T := htTime.2
    constructor
    · linarith
    · exact hT
  have hDecayE := ae_mono (Measure.restrict_mono hEsub le_rfl) hDecay
  have hSliceE := ae_mono (Measure.restrict_mono hEsub le_rfl) hSlice
  have hBandE := ae_mono (Measure.restrict_mono hEsub le_rfl) hBand
  have hBandJ : ∀ᵐ s ∂volume.restrict E,
      ∀ᵐ t ∂volume.restrict J,
      ∀ᵐ x ∂volume.restrict D,
        v (x,t)-u (x,t) ≤ Cinf*(t-s)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+2*p.val)) *
          (eLpNorm (fun x => v (x,s)-u (x,s)) 2 (volume.restrict D)).toReal^
            (2*p.val/((n:ℝ)*(p.val-2)+2*p.val)) := by
    filter_upwards [hBandE,ae_restrict_mem hEmeas] with s hsBand hsE
    exact ae_mono (Measure.restrict_mono (hJsub s hsE) le_rfl) hsBand
  have hGood : ∀ᵐ s ∂volume.restrict E,
      (Integrable (fun x => (v (x,s)-u (x,s))^2) (volume.restrict D) ∧
        (∫ x in D, (v (x,s)-u (x,s))^2) ≤
          C2*M^(1+p.val/((n:ℝ)*(p.val-2)+p.val))*(s-b)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val))) ∧
      MemLp (fun x => v (x,s)-u (x,s)) 2 (volume.restrict D) ∧
      (∀ᵐ t ∂volume.restrict J,
        ∀ᵐ x ∂volume.restrict D,
          v (x,t)-u (x,t) ≤ Cinf*(t-s)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+2*p.val)) *
            (eLpNorm (fun x => v (x,s)-u (x,s)) 2 (volume.restrict D)).toReal^
              (2*p.val/((n:ℝ)*(p.val-2)+2*p.val))) := by
    filter_upwards [hDecayE,hSliceE,hBandJ] with s hsDecay hsSlice hsLinfty
    exact ⟨hsDecay,hsSlice,hsLinfty⟩
  have hEpos : volume E ≠ 0 := by
    rw [Real.volume_Ioo]
    have hleft : PParabolic.Regularity.Internal.LocalEnergy.Moser.dyadicRadius b T (k+3) <
        PParabolic.Regularity.Internal.LocalEnergy.Moser.dyadicRadius b T (k+2) := by
      simpa only [show k+3=(k+2)+1 by omega] using
        PParabolic.Regularity.Internal.LocalEnergy.Moser.dyadicRadius_succ_lt hbt (k+2)
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr hleft))
  obtain ⟨s,hsE,hGood⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hEpos hGood
  rcases hGood with ⟨hDecayS,hSliceS,hLinftyS⟩
  let L : ℝ := (eLpNorm (fun x => v (x,s)-u (x,s)) 2 (volume.restrict D)).toReal
  have hL : 0 ≤ L := ENNReal.toReal_nonneg
  have hYeq : (∫ x in D, (v (x,s)-u (x,s))^2) = L^2 := by
    have hh := PParabolic.Boundary.Internal.Necessity.eLpNorm_toReal_power_eq_integral_norm (volume.restrict D) 2
      (by norm_num) (by simpa using hSliceS)
    simpa only [Real.rpow_two,Real.norm_eq_abs,sq_abs,ENNReal.ofReal_ofNat,L] using hh.symm
  have hfinal : ∀ᵐ t ∂volume.restrict J, ∀ᵐ x ∂volume.restrict D,
      v (x,t)-u (x,t) ≤
        (Cinf*C2^(p.val/((n:ℝ)*(p.val-2)+2*p.val)) *
          ((16:ℝ)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+2*p.val)))⁻¹ *
          ((16:ℝ)^(-((n:ℝ)/((n:ℝ)*(p.val-2)+p.val))*
            (p.val/((n:ℝ)*(p.val-2)+2*p.val))))⁻¹) *
          M^(p.val/((n:ℝ)*(p.val-2)+p.val)) *
          (t-b)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val)) := by
    filter_upwards [hLinftyS,ae_restrict_mem hJmeas] with t ht htJ
    filter_upwards [ht] with x hx
    have hg := dyadic_band_start_geometry hbt k hsE htJ.1 htJ.2.2
    have hX := compose_l2_linf_time_bounds p hn hp hM hC2 hCinf
      hg.1 hg.2.1 hg.2.2.1 hg.2.2.2.1
      hDecayS.2 hYeq hL hx
    simpa only [neg_div] using hX
  exact hfinal

/-- The exact original difference data produce their almost-everywhere and
pointwise-in-space difference smoothing bounds. -/
theorem _root_.PParabolic.difference_smoothing_degenerate
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Set (PParabolic.Space n)) (_hD : IsOpen D)
      (b T : ℝ) (_hbt : b < T)
      (u v : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u Gu →
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T v Gv →
      (∃ B : ℝ, ∀ᵐ t ∂volume.restrict (Ioo b T),
        MemLp (fun x => u (x,t)) 2 (volume.restrict D) ∧
        MemLp (fun x => v (x,t)) 2 (volume.restrict D) ∧
        (∫ x in D, |u (x,t)|^2)+(∫ x in D, |v (x,t)|^2) ≤ B) →
      (∃ B : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T,
        0 ≤ v y-u y ∧ v y-u y ≤ B) →
      (∀ᵐ t ∂volume.restrict (Ioo b T), ∃ w : PParabolic.FunctionSpaces.W10pFunction D p.q,
        (fun x => v (x,t)-u (x,t)) =ᵐ[volume.restrict D] w.toFun ∧
        (fun x i => (Gv (x,t)-Gu (x,t)) i) =ᵐ[volume.restrict D] w.grad) →
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T),
        (∀ y, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) y) →
        (∫ y, -(v y-u y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y+
          inner ℝ (PParabolic.Equation.pFlux p (Gv y)-PParabolic.Equation.pFlux p (Gu y))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤ 0) →
      ∀ M : ℝ, 0 ≤ M →
      (∀ᵐ t ∂volume.restrict (Ioo b T),
        (∫⁻ x in D, ENNReal.ofReal (v (x,t)-u (x,t))) ≤ ENNReal.ofReal M) →
      let lam := (n:ℝ)*(p.val-2)+p.val
      let O := D ×ˢ Ioo b T
      (∀ᵐ t ∂volume.restrict (Ioo b T), ∀ᵐ x ∂volume.restrict D,
        v (x,t)-u (x,t) ≤ C*M^(p.val/lam)*(t-b)^(-(n:ℝ)/lam)) ∧
      ((∀ z : O,
        PParabolic.pastEssLiminf O u z = (u z.val : EReal) ∧
        PParabolic.pastEssLiminf O v z = (v z.val : EReal)) →
        ∀ z : O, v z.val-u z.val ≤
          C*M^(p.val/lam)*(z.val.2-b)^(-(n:ℝ)/lam)) := by
  obtain ⟨C2,hC2,H2⟩ := PParabolic.Boundary.Internal.Necessity.exists_original_difference_L2_bound hn p hp
  obtain ⟨Cinf,hCinf,Hinf⟩ := PParabolic.Boundary.Internal.Necessity.exists_original_difference_L2_to_Linfty_constant hn p hp
  let lam : ℝ := (n:ℝ)*(p.val-2)+p.val
  let C : ℝ := Cinf*C2^(p.val/((n:ℝ)*(p.val-2)+2*p.val)) *
    ((16:ℝ)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+2*p.val)))⁻¹ *
    ((16:ℝ)^(-((n:ℝ)/((n:ℝ)*(p.val-2)+p.val)) *
      (p.val/((n:ℝ)*(p.val-2)+2*p.val))))⁻¹
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro D hD b T hbt u v Gu Gv hu hv hL2 hb htrace hres M hM hmass
  have hDecay := H2 D hD b T hbt u v Gu Gv hu hv hL2 hb htrace hres M hM hmass
  have hLinfty := Hinf D hD b T hbt u v Gu Gv hu hv hL2 hb htrace hres
  obtain ⟨B2,hSlice⟩ := PParabolic.Comparison.Internal.difference_uniform_slice_square_bound D b T u v hL2
  have hband (k : ℕ) : ∀ᵐ t ∂volume.restrict
      ((Set.Ioc (PParabolic.Regularity.Internal.LocalEnergy.Moser.dyadicRadius b T (k+1))
        (PParabolic.Regularity.Internal.LocalEnergy.Moser.dyadicRadius b T k)) ∩ Ioo b T),
      ∀ᵐ x ∂volume.restrict D,
        v (x,t)-u (x,t) ≤
          C*M^(p.val/((n:ℝ)*(p.val-2)+p.val))*
            (t-b)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val)) := by
    have hSliceMem : ∀ᵐ s ∂volume.restrict (Ioo b T),
        MemLp (fun x => v (x,s)-u (x,s)) 2 (volume.restrict D) :=
      hSlice.mono fun _ hs => hs.1
    have hh := Wiener.Necessity.ae_difference_smoothing_on_dyadic_band p hn hp D b T hbt
      u v M C2 Cinf hM hC2 hCinf
      (by simpa only [lam] using hDecay) hLinfty hSliceMem k
    simpa only [C,lam,neg_div] using hh
  have hAEall : ∀ᵐ t ∂volume, ∀ k : ℕ,
      t ∈ (Set.Ioc (PParabolic.Regularity.Internal.LocalEnergy.Moser.dyadicRadius b T (k+1))
        (PParabolic.Regularity.Internal.LocalEnergy.Moser.dyadicRadius b T k) ∩ Ioo b T) →
      ∀ᵐ x ∂volume.restrict D,
        v (x,t)-u (x,t) ≤
          C*M^(p.val/((n:ℝ)*(p.val-2)+p.val))*
            (t-b)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val)) := by
    apply ae_all_iff.mpr
    intro k
    exact (ae_restrict_iff' (measurableSet_Ioc.inter measurableSet_Ioo)).mp (hband k)
  have hAE : ∀ᵐ t ∂volume.restrict (Ioo b T), ∀ᵐ x ∂volume.restrict D,
      v (x,t)-u (x,t) ≤
        C*M^(p.val/((n:ℝ)*(p.val-2)+p.val))*
          (t-b)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val)) := by
    filter_upwards [ae_restrict_of_ae hAEall,ae_restrict_mem measurableSet_Ioo]
      with t ht htime
    obtain ⟨k,hlo,hhi⟩ := Wiener.Necessity.exists_dyadic_time_band hbt htime.1 htime.2
    exact ht k ⟨⟨hlo,hhi⟩,htime⟩
  dsimp only
  refine ⟨?_,?_⟩
  · simpa [lam] using hAE
  · intro hrep z
    let O := D ×ˢ Ioo b T
    let g : PParabolic.Space n × ℝ → ℝ := fun y =>
      C*M^(p.val/((n:ℝ)*(p.val-2)+p.val))*
        (y.2-b)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val))
    have hO : IsOpen O := hD.prod isOpen_Ioo
    have hO : IsOpen O := hD.prod isOpen_Ioo
    have hg : ContinuousOn g O := by
      intro y hy
      dsimp [g]
      have hcoef : ContinuousAt (fun _ : PParabolic.Space n × ℝ =>
          C*M^(p.val/((n:ℝ)*(p.val-2)+p.val))) y := continuousAt_const
      have htime : ContinuousAt (fun z : PParabolic.Space n × ℝ => z.2-b) y :=
        (continuous_snd.continuousAt.sub continuousAt_const)
      have hpos : 0 < y.2-b := sub_pos.mpr hy.2.1
      have hpow : ContinuousAt (fun r : ℝ => r^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val))) (y.2-b) :=
        Real.continuousAt_rpow_const (y.2-b)
          (-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val)) (Or.inl (ne_of_gt hpos))
      have hpowComp : ContinuousAt
          (fun z : PParabolic.Space n × ℝ => (z.2-b)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val))) y :=
        ContinuousAt.comp (f := fun z : PParabolic.Space n × ℝ => z.2-b)
          (g := fun r : ℝ => r^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val)))
          (x := y) hpow htime
      exact (hcoef.mul hpowComp).continuousWithinAt
    let μ : Measure (PParabolic.Space n) := volume.restrict D
    let ν : Measure ℝ := volume.restrict (Ioo b T)
    have hmeasure : μ.prod ν = volume.restrict O := by
      dsimp [μ,ν,O]
      rw [Measure.prod_restrict,← Measure.volume_eq_prod]
    have hf : AEStronglyMeasurable (fun y : PParabolic.Space n × ℝ => v y-u y) (μ.prod ν) := by
      dsimp [μ,ν,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure]
      exact (hv.value_memLp.sub hu.value_memLp).aestronglyMeasurable
    have hgmeas : AEStronglyMeasurable g (μ.prod ν) := by
      rw [hmeasure]
      exact hg.aestronglyMeasurable hO.measurableSet
    have hprod : ∀ᵐ y ∂(μ.prod ν), v y-u y ≤ g y :=
      PParabolic.Regularity.Internal.Necessity.ae_prod_le_of_ae_sections μ ν
        (fun y => v y-u y) g hf hgmeas hAE
    have hAEO : (fun y => v y-u y) ≤ᵐ[volume.restrict O] g := by
      rw [← hmeasure]
      exact hprod
    have hpast := Wiener.Necessity.past_lower_difference_continuous_bound O hO u v g z hAEO hg
      (hrep z).1 (hrep z).2
    dsimp [g] at hpast
    linarith


end Wiener.Necessity
