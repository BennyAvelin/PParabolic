/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Elliptic.EllipticBoundaryDecay.Foundation
public import PParabolic.Elliptic.EllipticBoundaryDecay.DegenerateClock
public import PParabolic.Elliptic.EllipticBoundaryDecay.SingularClock
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Wiener.Comparison

private theorem exists_elliptic_positivity_clock {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (ν : ℝ) (hν : 0 < ν) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ b ≤ 1/2 ∧
    ∀ (D : Set (PParabolic.Space n)) (x0 : PParabolic.Space n) (r0 F : ℝ)
      (w : PParabolic.Space n → ℝ) (G : PParabolic.Space n → PParabolic.HilbertVec n),
      PParabolic.Elliptic.Internal.Comparison.BoundaryDecayData p ν D x0 r0 F w G →
      ∀ r : ℝ, 0 < r → r < r0 → 0 < PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w r →
        ∃ M : ℝ, (M : EReal) = PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w r ∧
        ∃ τ : ℝ, 0 < τ ∧ τ ≤ a * M^(2-p.val) * r^p.val ∧
          (∀ᵐ x ∂volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 (r/12)),
            b * M ≤ PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M (x,τ)) := by
  rcases hp with ⟨hpLow,hp2⟩ | hpDeg
  · obtain ⟨cStar,c,hcStar,hc,hSing⟩ :=
      PParabolic.Elliptic.Internal.Comparison.exists_elliptic_singular_positivity_clock hn p hpLow hp2
    obtain ⟨a0,b0,ha0,hb0,hSingν⟩ := hSing ν hν
    let a := a0
    let b := min b0 (1/2:ℝ)
    have hb : 0 < b := by
      dsimp [b]
      exact lt_min hb0 (by norm_num)
    have hbhalf : b ≤ 1/2 := by
      dsimp [b]
      exact min_le_right _ _
    refine ⟨a,b,ha0,hb,hbhalf,?_⟩
    intro D x0 r0 F w G hdata r hr hrr hmax
    dsimp only [a,b]
    obtain ⟨M,hMe,hout⟩ := hSingν D x0 r0 F w G hdata r hr hrr hmax
    dsimp only at hout
    obtain ⟨hτ,hτbound,hLam,hscale,hVlower,_hgain⟩ := hout
    let τ := (1/2:ℝ)*cStar*(r/12)^(p.val-(n:ℝ)*(2-p.val))*
      (ν*M*(volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 (r/12))).toReal)^(2-p.val)
    refine ⟨M,hMe,τ,hτ,hτbound,?_⟩
    have hMpos : 0 < M := by
      have hMext : (0:EReal) < (M:EReal) := by simpa [hMe] using hmax
      exact EReal.coe_lt_coe_iff.mp hMext
    have hble : b*M ≤ b0*M :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hMpos.le
    filter_upwards [hVlower] with x hx
    exact hble.trans hx
  · obtain ⟨a0,b0,ha0,hb0,hDeg⟩ :=
      PParabolic.Elliptic.Internal.Comparison.exists_elliptic_degenerate_positivity_clock hn p hpDeg ν hν
    let a := a0
    let b := min b0 (1/2:ℝ)
    have hb : 0 < b := by
      dsimp [b]
      exact lt_min hb0 (by norm_num)
    have hbhalf : b ≤ 1/2 := by
      dsimp [b]
      exact min_le_right _ _
    refine ⟨a,b,ha0,hb,hbhalf,?_⟩
    intro D x0 r0 F w G hdata r hr hrr hmax
    dsimp only [a,b]
    obtain ⟨M,hMe,τ,_hGood,hτ,hτbound,hVlower⟩ :=
      hDeg D x0 r0 F w G hdata r hr hrr hmax
    refine ⟨M,hMe,τ,hτ,hτbound,?_⟩
    have hMpos : 0 < M := by
      have hMext : (0:EReal) < (M:EReal) := by simpa [hMe] using hmax
      exact EReal.coe_lt_coe_iff.mp hMext
    have hble : b*M ≤ b0*M :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hMpos.le
    filter_upwards [hVlower] with x hx
    exact hble.trans hx

private theorem elliptic_boundary_forcing_dichotomy {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (ν : ℝ) (hν : 0 < ν) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ b ≤ 1/2 ∧
    ∀ (D : Set (PParabolic.Space n)) (x0 : PParabolic.Space n) (r0 F : ℝ)
      (w : PParabolic.Space n → ℝ) (G : PParabolic.Space n → PParabolic.HilbertVec n),
      PParabolic.Elliptic.Internal.Comparison.BoundaryDecayData p ν D x0 r0 F w G →
      ∀ r : ℝ, 0 < r → r < r0 →
        ∃ M : ℝ, (M : EReal) = PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w r ∧
        ∃ m : ℝ, (m : EReal) = PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w (r/12) ∧
        (0 < M → m ≤ (1-b)*M+a*F*M^(2-p.val)*r^p.val) ∧
        (a*F*M^(2-p.val)*r^p.val ≤ b*M/2 → m ≤ (1-b/2)*M) ∧
        (b*M/2 < a*F*M^(2-p.val)*r^p.val →
          M ≤ (2*a*F/b)^(1/(p.val-1))*r^(p.val/(p.val-1)) ∧
          m ≤ (2*a*F/b)^(1/(p.val-1))*r^(p.val/(p.val-1))) ∧
        m ≤ (1-b/2)*M+(2*a/b)^(1/(p.val-1))*F^(1/(p.val-1))*r^(p.val/(p.val-1)) := by
  obtain ⟨a,b,ha,hb,hbhalf,hclock⟩ := exists_elliptic_positivity_clock hn p hp ν hν
  have hpOne : 1 < p.val := by
    rcases hp with ⟨hpLow,_⟩ | hpDeg
    · have hn1 : (1:ℝ) < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
      have hratio : (1:ℝ) < 2*(n:ℝ)/((n:ℝ)+1) := by
        apply (lt_div_iff₀ (show (0:ℝ) < (n:ℝ)+1 by positivity)).2
        nlinarith
      exact lt_trans hratio hpLow
    · linarith
  have hpNe2 : p.val ≠ 2 := by
    rcases hp with ⟨_,hp2⟩ | hpDeg <;> linarith
  have hα : 0 < 1/(p.val-1) := one_div_pos.mpr (sub_pos.mpr hpOne)
  refine ⟨a,b,ha,hb,hbhalf,?_⟩
  intro D x0 r0 F w G hdata r hr hrr
  have hdataOrig := hdata
  obtain ⟨_,_,_,_,hF,_,_,_,_,_⟩ := hdata
  have hmaxData := PParabolic.Elliptic.Internal.Comparison.boundaryMaximum_exact_and_monotone hn p hp ν hν D x0 r0 F w G hdataOrig
  obtain ⟨M,hM,hM0⟩ := hmaxData.1 r hr hrr
  have hrSmall : 0 < r/12 := by positivity
  have hrrSmall : r/12 < r0 := by nlinarith
  obtain ⟨m,hm,hm0⟩ := hmaxData.1 (r/12) hrSmall hrrSmall
  have hmono : PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w (r/12) ≤ PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w r :=
    hmaxData.2 (r/12) r hrSmall (by nlinarith) hrr
  have hmleM : m ≤ M := by
    apply EReal.coe_le_coe_iff.mp
    rw [hm,hM]
    exact hmono
  have hfirst : 0 < M → m ≤ (1-b)*M+a*F*M^(2-p.val)*r^p.val := by
    intro hMpos
    have hMext : 0 < PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w r := by
      rw [← hM]
      exact EReal.coe_lt_coe_iff.mpr hMpos
    obtain ⟨M',hM',τ,hτ,hτbound,hV⟩ :=
      hclock D x0 r0 F w G hdataOrig r hr hrr hMext
    have hMM : M' = M := EReal.coe_injective (hM'.trans hM.symm)
    subst M'
    have hpoint : ∀ᵐ x ∂volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 (r/12)),
        D.indicator w x ≤ (1-b)*M+F*τ := by
      filter_upwards [hV] with x hx
      dsimp [PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution] at hx
      linarith
    obtain ⟨hDopen,_,_,_,_,_,_,_,hpos,_⟩ := hdataOrig
    have hpos0 : ∀ᵐ x ∂volume, x ∈ D ∩ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0 → 0 ≤ w x :=
      (ae_restrict_iff' (hDopen.inter (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 r0)).measurableSet).mp hpos
    have hposSmall : ∀ᵐ x ∂volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 (r/12)),
        0 ≤ D.indicator w x := by
      filter_upwards [ae_mono Measure.restrict_le_self hpos0,
        ae_restrict_mem (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 (r/12)).measurableSet] with x hx hxsmall
      by_cases hxD : x ∈ D
      · simp only [indicator_of_mem hxD]
        exact hx ⟨hxD, hxsmall.trans hrrSmall⟩
      · simp only [indicator_of_notMem hxD, le_rfl]
    have hpointE : ∀ᵐ x ∂volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 (r/12)),
        ((D.indicator w x : ℝ) : EReal) ≤ ((1-b)*M+F*τ : ℝ) :=
      hpoint.mono fun _ hx => EReal.coe_le_coe_iff.mpr hx
    have hlowE : ∀ᵐ x ∂volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 (r/12)),
        (0:EReal) ≤ ((D.indicator w x : ℝ) : EReal) :=
      hposSmall.mono fun _ hx => EReal.coe_le_coe_iff.mpr hx
    have hball : (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 (r/12)).Nonempty := by
      refine ⟨x0, ?_⟩
      simpa only [PParabolic.Elliptic.Internal.Comparison.centeredBall, mem_ofPred_eq, sub_self, PParabolic.spatialLength,
        Pi.zero_apply, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero,
        Real.sqrt_zero] using hrSmall
    have hμ : volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 (r/12)) ≠ 0 := by
      intro hzero
      exact (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 (r/12)).measure_pos volume hball |>.ne'
        (Measure.restrict_eq_zero.mp hzero)
    have hess : PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w (r/12) ≤
        (((1-b)*M+F*τ : ℝ) : EReal) := by
      change essSup (fun x => ((D.indicator w x : ℝ) : EReal))
        (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 (r/12))) ≤ _
      have hfbdd : IsCoboundedUnder (· ≤ ·)
          (ae (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 (r/12))))
          (fun x => ((D.indicator w x : ℝ) : EReal)) :=
        @isCoboundedUnder_le_of_eventually_le EReal (PParabolic.Space n) inferInstance
          (ae (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 (r/12))))
          (ae_neBot.mpr hμ) _ 0 hlowE
      exact essSup_le_of_ae_le _ hpointE hfbdd
    have hmAffine : m ≤ (1-b)*M+F*τ := by
      apply EReal.coe_le_coe_iff.mp
      rw [hm]
      exact hess
    have hforce : F*τ ≤ F*(a*M^(2-p.val)*r^p.val) :=
      mul_le_mul_of_nonneg_left hτbound hF
    calc
      m ≤ (1-b)*M+F*τ := hmAffine
      _ ≤ (1-b)*M+F*(a*M^(2-p.val)*r^p.val) := add_le_add le_rfl hforce
      _ = (1-b)*M+a*F*M^(2-p.val)*r^p.val := by ring
  have hsecond : a*F*M^(2-p.val)*r^p.val ≤ b*M/2 → m ≤ (1-b/2)*M := by
    intro hsmall
    by_cases hMpos : 0 < M
    · have h := hfirst hMpos
      nlinarith
    · have hMzero : M = 0 := le_antisymm (le_of_not_gt hMpos) hM0
      have hmzero : m = 0 := by rw [hMzero] at hmleM; linarith [hm0]
      rw [hmzero,hMzero]
      simp
  have hthird : b*M/2 < a*F*M^(2-p.val)*r^p.val →
      M ≤ (2*a*F/b)^(1/(p.val-1))*r^(p.val/(p.val-1)) ∧
      m ≤ (2*a*F/b)^(1/(p.val-1))*r^(p.val/(p.val-1)) := by
    intro hlarge
    by_cases hMpos : 0 < M
    · have hFpos : 0 < F := by
        by_contra hnot
        have hFzero : F = 0 := le_antisymm (le_of_not_gt hnot) hF
        have hbad : b*M/2 < 0 := by simpa [hFzero] using hlarge
        nlinarith [mul_pos hb hMpos]
      let u := M^(p.val-2)
      let v := M^(2-p.val)
      let c := (2/b)*u
      have hu : 0 < u := Real.rpow_pos_of_pos hMpos _
      have hc : 0 < c := by dsimp [c]; exact mul_pos (by positivity) hu
      have huv : u*v = 1 := by
        dsimp [u,v]
        rw [← Real.rpow_add hMpos]
        have hexp : (p.val-2)+(2-p.val)=0 := by ring
        rw [hexp,Real.rpow_zero]
      have hMpow : M^(p.val-1) = u*M := by
        dsimp [u]
        rw [show p.val-1=(p.val-2)+1 by ring,Real.rpow_add hMpos,Real.rpow_one]
      have hscaled : M^(p.val-1) < (2*a*F/b)*r^p.val := by
        have hs := mul_lt_mul_of_pos_left hlarge hc
        calc
          M^(p.val-1) = c*(b*M/2) := by
            calc
              M^(p.val-1) = u*M := hMpow
              _ = c*(b*M/2) := by dsimp [c]; field_simp [hb.ne']
          _ < c*(a*F*v*r^p.val) := hs
          _ = (2*a*F/b)*r^p.val := by
            calc
              c*(a*F*v*r^p.val) = (2*a*F/b)*r^p.val*(u*v) := by
                dsimp [c]
                field_simp [hb.ne']
              _ = (2*a*F/b)*r^p.val := by rw [huv]; ring
      let α := 1/(p.val-1)
      have hroot := Real.rpow_le_rpow
        (Real.rpow_nonneg hMpos.le _) hscaled.le hα.le
      have hleft : (M^(p.val-1))^α = M := by
        rw [← Real.rpow_mul hMpos.le]
        rw [show (p.val-1)*α=1 by dsimp [α]; field_simp [(sub_pos.mpr hpOne).ne']]
        exact Real.rpow_one M
      have hright : ((2*a*F/b)*r^p.val)^α =
          (2*a*F/b)^α*r^(p.val/(p.val-1)) := by
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hr.le _)]
        rw [← Real.rpow_mul hr.le]
        have hExpEq : p.val*α=p.val/(p.val-1) := by
          dsimp [α]
          field_simp [(sub_pos.mpr hpOne).ne']
        rw [hExpEq]
      rw [hleft,hright] at hroot
      exact ⟨hroot, hmleM.trans hroot⟩
    · have hMzero : M = 0 := le_antisymm (le_of_not_gt hMpos) hM0
      have hexp : 2-p.val ≠ 0 := by
        intro h
        apply hpNe2
        linarith
      have hFalse : False := by
        rw [hMzero] at hlarge
        rw [Real.zero_rpow hexp] at hlarge
        norm_num at hlarge
      exact hFalse.elim
  have hfinal : m ≤ (1-b/2)*M+
      (2*a/b)^(1/(p.val-1))*F^(1/(p.val-1))*r^(p.val/(p.val-1)) := by
    by_cases hsmall : a*F*M^(2-p.val)*r^p.val ≤ b*M/2
    · have hm := hsecond hsmall
      have hcoef : 0 ≤ 1-b/2 := by linarith
      have hMnon : 0 ≤ M := hM0
      have hadd : 0 ≤ (1-b/2)*M := mul_nonneg hcoef hMnon
      have htail : 0 ≤ (2*a/b)^(1/(p.val-1))*F^(1/(p.val-1))*r^(p.val/(p.val-1)) := by
        positivity
      linarith
    · have hlarge : b*M/2 < a*F*M^(2-p.val)*r^p.val := lt_of_not_ge hsmall
      obtain ⟨_hMbound,hmbound⟩ := hthird hlarge
      have hsplit : (2*a*F/b)^(1/(p.val-1)) =
          (2*a/b)^(1/(p.val-1))*F^(1/(p.val-1)) := by
        rw [show 2*a*F/b=(2*a/b)*F by ring,
          Real.mul_rpow (by positivity) hF]
      rw [hsplit] at hmbound
      have hcoef : 0 ≤ 1-b/2 := by linarith
      have hMnon : 0 ≤ M := hM0
      have hadd : 0 ≤ (1-b/2)*M := mul_nonneg hcoef hMnon
      exact hmbound.trans (le_add_of_nonneg_left hadd)
  refine ⟨M,hM,m,hm,hfirst,hsecond,hthird,hfinal⟩

private theorem exists_elliptic_boundary_contraction {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (ν : ℝ) (hν : 0 < ν) :
    ∃ γ C : ℝ, 0 < γ ∧ γ < 1 ∧ 0 ≤ C ∧
    ∀ (D : Set (PParabolic.Space n)) (x0 : PParabolic.Space n) (r0 F : ℝ)
      (w : PParabolic.Space n → ℝ) (G : PParabolic.Space n → PParabolic.HilbertVec n),
      PParabolic.Elliptic.Internal.Comparison.BoundaryDecayData p ν D x0 r0 F w G →
      ∀ r : ℝ, 0 < r → r < r0 →
        PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w (r/12) ≤ (γ : EReal)*PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w r +
          ((C*F^(1/(p.val-1))*r^(p.val/(p.val-1)) : ℝ) : EReal) := by
  obtain ⟨a,b,ha,hb,hbhalf,hdich⟩ :=
    elliptic_boundary_forcing_dichotomy hn p hp ν hν
  let γ := 1-b/2
  let C := (2*a/b)^(1/(p.val-1))
  have hγ : 0 < γ := by dsimp [γ]; linarith
  have hγ1 : γ < 1 := by dsimp [γ]; linarith
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨γ,C,hγ,hγ1,hC,?_⟩
  intro D x0 r0 F w G hdata r hr hrr
  obtain ⟨M,hM,m,hm,_hfirst,_hsecond,_hthird,hfinal⟩ :=
    hdich D x0 r0 F w G hdata r hr hrr
  have hfinalE : (m:EReal) ≤
      (((1-b/2)*M+(2*a/b)^(1/(p.val-1))*F^(1/(p.val-1))*
        r^(p.val/(p.val-1)) : ℝ) : EReal) :=
    EReal.coe_le_coe_iff.mpr hfinal
  rw [← hm,← hM]
  simpa [γ,C,EReal.coe_add,EReal.coe_mul] using hfinalE

private theorem p2e_weighted_tail_bound {γ s : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hs0 : 0 < s) (hs1 : s < 1) (j k0 : ℕ) (_hk0 : k0 ≤ j) :
    (∑ k ∈ (Finset.range j).filter (fun k => k0 ≤ k),
      γ^(j-1-k)*s^k) ≤ s^k0/(1-γ) := by
  classical
  let S := (Finset.range j).filter (fun k => k0 ≤ k)
  let f : ℕ → ℕ := fun k => j-1-k
  let I := S.image f
  have hpow (k : ℕ) (hk : k ∈ S) : s^k ≤ s^k0 := by
    have hk0k : k0 ≤ k := (Finset.mem_filter.mp hk).2
    have heq : k = k0+(k-k0) := by omega
    rw [heq,pow_add]
    calc
      s^k0*s^(k-k0) ≤ s^k0*1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ hs0.le hs1.le) (pow_nonneg hs0.le _)
      _ = s^k0 := mul_one _
  have hinj : Set.InjOn f S := by
    intro k₁ hk₁ k₂ hk₂ heq
    have hk₁lt : k₁ < j := Finset.mem_range.mp (Finset.mem_filter.mp hk₁).1
    have hk₂lt : k₂ < j := Finset.mem_range.mp (Finset.mem_filter.mp hk₂).1
    dsimp [f] at heq
    omega
  have hI : I ⊆ Finset.range j := by
    intro i hi
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi
    have hklt : k < j := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
    dsimp [I,S,f]
    exact Finset.mem_range.mpr (by omega)
  have hsumImage : (∑ k ∈ S, γ^(f k)) = ∑ i ∈ I, γ^i := by
    dsimp [I]
    simpa using (Finset.sum_image (s := S) (f := fun i => γ^i) (g := f) hinj).symm
  have hsumSub : (∑ i ∈ I, γ^i) ≤ ∑ i ∈ Finset.range j, γ^i :=
    Finset.sum_le_sum_of_subset_of_nonneg hI (by
      intro i hi hnot
      exact pow_nonneg hγ0 _)
  have hden : 0 < 1-γ := by linarith
  have hgeomId (j : ℕ) : (1-γ)*(∑ i ∈ Finset.range j, γ^i) = 1-γ^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      calc
        (1-γ)*(∑ i ∈ Finset.range (j+1), γ^i) =
            (1-γ)*(∑ i ∈ Finset.range j, γ^i)+(1-γ)*γ^j := by
              rw [Finset.sum_range_succ]
              ring
        _ = (1-γ^j)+(1-γ)*γ^j := by rw [ih]
        _ = 1-γ^(j+1) := by rw [pow_succ]; ring
  have hgeom : (∑ i ∈ Finset.range j, γ^i) ≤ 1/(1-γ) := by
    rw [le_div_iff₀ hden]
    calc
      (∑ i ∈ Finset.range j, γ^i)*(1-γ) = (1-γ)*(∑ i ∈ Finset.range j, γ^i) := by ring
      _ = 1-γ^j := hgeomId j
      _ ≤ 1 := by nlinarith [pow_nonneg hγ0 j]
  calc
    (∑ k ∈ S, γ^(j-1-k)*s^k) ≤ ∑ k ∈ S, γ^(j-1-k)*s^k0 := by
      apply Finset.sum_le_sum
      intro k hk
      exact mul_le_mul_of_nonneg_left (hpow k hk) (pow_nonneg hγ0 _)
    _ = s^k0*(∑ k ∈ S, γ^(j-1-k)) := by rw [← Finset.sum_mul]; ring
    _ = s^k0*(∑ i ∈ I, γ^i) := by rw [hsumImage]
    _ ≤ s^k0*(∑ i ∈ Finset.range j, γ^i) :=
      mul_le_mul_of_nonneg_left hsumSub (pow_nonneg hs0.le _)
    _ ≤ s^k0*(1/(1-γ)) := mul_le_mul_of_nonneg_left hgeom (pow_nonneg hs0.le _)
    _ = s^k0/(1-γ) := by ring

private def p2e_convolution (γ s : ℝ) (j : ℕ) : ℝ :=
  ∑ k ∈ Finset.range j, γ^(j-1-k)*s^k

private theorem p2e_convolution_succ (γ s : ℝ) (j : ℕ) :
    p2e_convolution γ s (j+1) =
      γ*p2e_convolution γ s j + s^j := by
  have hterms : (∑ k ∈ Finset.range j, γ^(j-k)*s^k) =
      γ*(∑ k ∈ Finset.range j, γ^(j-1-k)*s^k) := by
    calc
      (∑ k ∈ Finset.range j, γ^(j-k)*s^k) =
          ∑ k ∈ Finset.range j, γ^(j-1-k+1)*s^k := by
            apply Finset.sum_congr rfl
            intro k hk
            have hklt := Finset.mem_range.mp hk
            congr 2
            omega
      _ = ∑ k ∈ Finset.range j, (γ^(j-1-k)*γ)*s^k := by
            apply Finset.sum_congr rfl
            intro k hk
            rw [pow_succ]
      _ = γ*(∑ k ∈ Finset.range j, γ^(j-1-k)*s^k) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro k hk
            ring
  dsimp [p2e_convolution]
  rw [show j+1 = Nat.succ j by omega, Finset.sum_range_succ]
  simp only [Nat.sub_self, pow_zero, one_mul]
  rw [hterms]

private theorem p2e_radius_succ (rStar : ℝ) (j : ℕ) :
    (12:ℝ)^(-((j+1:ℕ):ℝ))*rStar =
      ((12:ℝ)^(-(j:ℝ))*rStar)/12 := by
  have hexp : -((j+1:ℕ):ℝ) = -(j:ℝ)+(-1:ℝ) := by norm_num; ring
  have hpow : (12:ℝ)^((-1:ℝ)) = 1/12 := by
    rw [Real.rpow_neg (by norm_num : 0 ≤ (12:ℝ)), Real.rpow_one]
    norm_num
  rw [hexp, Real.rpow_add (by norm_num : 0 < (12:ℝ)), hpow]
  ring

private theorem p2e_radius_pos_le (rStar : ℝ) (hrStar : 0 < rStar) (j : ℕ) :
    0 < (12:ℝ)^(-(j:ℝ))*rStar ∧ (12:ℝ)^(-(j:ℝ))*rStar ≤ rStar := by
  constructor
  · exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hrStar
  · have hpow := Real.rpow_le_one_of_one_le_of_nonpos
      (show (1:ℝ) ≤ 12 by norm_num)
      (neg_nonpos.mpr (Nat.cast_nonneg j))
    nlinarith [mul_le_mul_of_nonneg_right hpow hrStar.le]

private theorem p2e_convolution_tendsto {γ s : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hs0 : 0 ≤ s) (hs1 : s < 1) :
    Tendsto (p2e_convolution γ s) atTop (𝓝 0) := by
  let ρ := max γ s
  have hρ0 : 0 ≤ ρ := le_trans hγ0 (le_max_left _ _)
  have hρ1 : ρ < 1 := max_lt hγ1 hs1
  have hmul : Tendsto (fun j : ℕ => (j:ℝ)*ρ^j) atTop (𝓝 0) :=
    tendsto_self_mul_const_pow_of_lt_one hρ0 hρ1
  have hpow : Tendsto (fun j : ℕ => ρ^j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1
  have hboundSeq : Tendsto (fun j : ℕ => ((j:ℝ)+1)*ρ^j) atTop (𝓝 0) := by
    have hadd := hmul.add hpow
    convert hadd using 1 <;> ext j <;> simp [add_mul]
  have hshift : Tendsto (fun j : ℕ => p2e_convolution γ s (j+1)) atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨?_,?_⟩
    · intro a ha
      filter_upwards with j
      have hnon : 0 ≤ p2e_convolution γ s (j+1) := by
        apply Finset.sum_nonneg
        intro k hk
        exact mul_nonneg (pow_nonneg hγ0 _) (pow_nonneg hs0 _)
      exact lt_of_lt_of_le ha hnon
    · intro a ha
      have hevent : ∀ᶠ j : ℕ in atTop, ((j:ℝ)+1)*ρ^j < a :=
        hboundSeq.eventually (Iio_mem_nhds ha)
      filter_upwards [hevent] with j hj
      have hupper : p2e_convolution γ s (j+1) ≤ ((j:ℝ)+1)*ρ^j := by
        dsimp [p2e_convolution]
        have hterm : ∀ k ∈ Finset.range (j+1),
            γ^((j+1)-1-k)*s^k ≤ ρ^j := by
          intro k hk
          have hklt : k < j+1 := Finset.mem_range.mp hk
          have hk_le : k ≤ j := by omega
          have hγpow : γ^(j-k) ≤ ρ^(j-k) :=
            pow_le_pow_left₀ hγ0 (le_max_left γ s) _
          have hspow : s^k ≤ ρ^k := pow_le_pow_left₀ hs0 (le_max_right γ s) _
          have hsum : j-k+k = j := by omega
          calc
            γ^((j+1)-1-k)*s^k = γ^(j-k)*s^k := by simp
            _ ≤ ρ^(j-k)*ρ^k := mul_le_mul hγpow hspow (pow_nonneg hs0 _)
                (pow_nonneg hρ0 _)
            _ = ρ^j := by rw [← pow_add, hsum]
        calc
          (∑ k ∈ Finset.range (j+1), γ^((j+1)-1-k)*s^k) ≤
              ∑ k ∈ Finset.range (j+1), ρ^j := by
                apply Finset.sum_le_sum
                intro k hk
                exact hterm k hk
          _ = ((j:ℝ)+1)*ρ^j := by simp [Finset.sum_const, Nat.cast_add]
      exact lt_of_le_of_lt hupper hj
  have hpred : Tendsto (fun j : ℕ => j-1) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    have hevent : ∀ᶠ j : ℕ in atTop, b+1 ≤ j :=
      eventually_atTop.2 ⟨b+1, fun j hj => hj⟩
    filter_upwards [hevent] with j hj
    have hb_lt : b < j := by omega
    omega
  have hcomp := hshift.comp hpred
  have heq : (fun j : ℕ => p2e_convolution γ s ((j-1)+1)) =ᶠ[atTop]
      (p2e_convolution γ s) := by
    have hevent : ∀ᶠ j : ℕ in atTop, 1 ≤ j :=
      eventually_atTop.2 ⟨1, fun j hj => hj⟩
    filter_upwards [hevent] with j hj
    have h : (j-1)+1=j := Nat.sub_add_cancel hj
    rw [h]
  exact Filter.Tendsto.congr' heq hcomp

private theorem elliptic_boundary_geometric_iteration {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (ν : ℝ) (hν : 0 < ν) :
    ∃ γ C : ℝ, 0 < γ ∧ γ < 1 ∧ 0 ≤ C ∧
    ∀ (D : Set (PParabolic.Space n)) (x0 : PParabolic.Space n) (r0 F : ℝ)
      (w : PParabolic.Space n → ℝ) (G : PParabolic.Space n → PParabolic.HilbertVec n),
      PParabolic.Elliptic.Internal.Comparison.BoundaryDecayData p ν D x0 r0 F w G →
      ∀ rStar : ℝ, 0 < rStar → rStar < r0 →
        let q := p.val/(p.val-1)
        (∀ j : ℕ, PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w ((12:ℝ)^(-(j:ℝ))*rStar) ≤
          ((γ^j : ℝ) : EReal)*PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w rStar +
            ((C*F^(1/(p.val-1))*rStar^q *
              ∑ k ∈ Finset.range j, γ^(j-1-k)*(12:ℝ)^(-q*(k:ℝ)) : ℝ) : EReal)) ∧
        (∀ j k0 : ℕ, k0 ≤ j →
          (∑ k ∈ (Finset.range j).filter (fun k => k0 ≤ k),
            γ^(j-1-k)*(12:ℝ)^(-q*(k:ℝ))) ≤ (12:ℝ)^(-q*(k0:ℝ))/(1-γ)) ∧
        Tendsto (fun j : ℕ => ∑ k ∈ Finset.range j,
          γ^(j-1-k)*(12:ℝ)^(-q*(k:ℝ))) atTop (𝓝 0) ∧
        Tendsto (PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨γ,C,hγ,hγ1,hC,hcontract⟩ :=
    exists_elliptic_boundary_contraction hn p hp ν hν
  have hpOne : 1 < p.val := by
    rcases hp with ⟨hpLow,_⟩ | hpDeg
    · have hn1 : (1:ℝ) < (n:ℝ) := by
        exact_mod_cast (show 1 < n by omega)
      have hratio : (1:ℝ) < 2*(n:ℝ)/((n:ℝ)+1) := by
        apply (lt_div_iff₀ (show (0:ℝ) < (n:ℝ)+1 by positivity)).2
        nlinarith
      exact lt_trans hratio hpLow
    · linarith
  refine ⟨γ,C,hγ,hγ1,hC,?_⟩
  intro D x0 r0 F w G hdata rStar hrStar hrStar0
  dsimp only
  let q : ℝ := p.val/(p.val-1)
  let α : ℝ := 1/(p.val-1)
  have hq : 0 < q := by
    dsimp [q]
    exact div_pos (by linarith) (sub_pos.mpr hpOne)
  have hα : 0 < α := by
    dsimp [α]
    exact one_div_pos.mpr (sub_pos.mpr hpOne)
  have hs : 0 < (12:ℝ)^(-q) ∧ (12:ℝ)^(-q) < 1 := by
    constructor
    · exact Real.rpow_pos_of_pos (by norm_num) _
    · apply Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
      linarith
  let s : ℝ := (12:ℝ)^(-q)
  have hsPow (k : ℕ) : s^k = (12:ℝ)^(-q*(k:ℝ)) := by
    dsimp [s]
    calc
      ((12:ℝ)^(-q))^k = ((12:ℝ)^(-q))^(k:ℝ) := by
        rw [← Real.rpow_natCast]
      _ = (12:ℝ)^((-q)*(k:ℝ)) := by
        rw [← Real.rpow_mul (by norm_num : 0 ≤ (12:ℝ))]
      _ = (12:ℝ)^(-q*(k:ℝ)) := by congr 1
  let rad : ℕ → ℝ := fun j => (12:ℝ)^(-(j:ℝ))*rStar
  have hrad (j : ℕ) : 0 < rad j ∧ rad j ≤ rStar := by
    dsimp [rad]
    exact p2e_radius_pos_le rStar hrStar j
  have hradlt (j : ℕ) : rad j < r0 := (hrad j).2.trans_lt hrStar0
  have hradSucc (j : ℕ) : rad (j+1)=rad j/12 := by
    dsimp [rad]
    exact p2e_radius_succ rStar j
  have hpowRadius (j : ℕ) : rad j^q = rStar^q*s^j := by
    dsimp [rad]
    calc
      ((12:ℝ)^(-(j:ℝ))*rStar)^q = ((12:ℝ)^(-(j:ℝ)))^q*rStar^q :=
        Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) hrStar.le
      _ = (12:ℝ)^((-(j:ℝ))*q)*rStar^q := by
        rw [← Real.rpow_mul (by norm_num : 0 ≤ (12:ℝ))]
      _ = rStar^q*s^j := by
        rw [hsPow]
        have hexp : (-(j:ℝ))*q = -q*(j:ℝ) := by ring
        rw [hexp]
        ring
  have hF : 0 ≤ F := by
    obtain ⟨_,_,_,_,hF,_,_,_,_,_⟩ := hdata
    exact hF
  have hsource (j : ℕ) : ∃ M : ℝ,
      (M:EReal)=PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w (rad j) ∧ 0 ≤ M :=
    PParabolic.Elliptic.Internal.Comparison.exists_real_boundaryMaximum_from_source hn p ν hν D x0 r0 F w G hdata
      (rad j) (hrad j).1 (hradlt j)
  let M : ℕ → ℝ := fun j => Classical.choose (hsource j)
  have hMspec (j : ℕ) : (M j:EReal)=PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w (rad j) :=
    (Classical.choose_spec (hsource j)).1
  have hMnon (j : ℕ) : 0 ≤ M j := (Classical.choose_spec (hsource j)).2
  have hbase : rad 0 = rStar := by simp [rad]
  have hMbase : (M 0:EReal)=PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w rStar := by
    simpa [hbase] using hMspec 0
  let A : ℝ := C*F^α*rStar^q
  have hA : 0 ≤ A := by
    dsimp [A]
    exact mul_nonneg (mul_nonneg hC (Real.rpow_nonneg hF _))
      (Real.rpow_nonneg hrStar.le _)
  have hrec (j : ℕ) : M (j+1) ≤ γ*M j+A*s^j := by
    have hstep := hcontract D x0 r0 F w G hdata (rad j) (hrad j).1 (hradlt j)
    rw [← hradSucc j,← hMspec (j+1),← hMspec j] at hstep
    have hterm : C*F^α*rad j^q = A*s^j := by
      dsimp [A]
      rw [hpowRadius j]
      ring
    have hstepTerm := hstep
    rw [show C*F^(1/(p.val-1))*rad j^(p.val/(p.val-1)) = A*s^j by
      simpa [α,q] using hterm] at hstepTerm
    have hstepCast : (M (j+1):EReal) ≤ ((γ*M j+A*s^j:ℝ):EReal) := by
      simpa [EReal.coe_mul,EReal.coe_add] using hstepTerm
    exact EReal.coe_le_coe_iff.mp hstepCast
  have hiterReal (j : ℕ) : M j ≤ γ^j*M 0+A*p2e_convolution γ s j := by
    induction j with
    | zero => simp [p2e_convolution]
    | succ j ih =>
        calc
          M (j+1) ≤ γ*M j+A*s^j := hrec j
          _ ≤ γ*(γ^j*M 0+A*p2e_convolution γ s j)+A*s^j :=
            add_le_add (mul_le_mul_of_nonneg_left ih hγ.le) le_rfl
          _ = γ^(j+1)*M 0+A*p2e_convolution γ s (j+1) := by
            rw [p2e_convolution_succ]
            rw [pow_succ]
            ring
  have hconvLim : Tendsto (p2e_convolution γ s) atTop (𝓝 0) :=
    p2e_convolution_tendsto hγ.le hγ1 hs.1.le hs.2
  have hpowLim : Tendsto (fun j : ℕ => γ^j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hγ.le hγ1
  have hupperLim : Tendsto
      (fun j : ℕ => γ^j*M 0+A*p2e_convolution γ s j) atTop (𝓝 0) := by
    have hleft := hpowLim.mul_const (M 0)
    have hright := hconvLim.const_mul A
    simpa using hleft.add hright
  have hMlim : Tendsto M atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨?_,?_⟩
    · intro a ha
      filter_upwards with j
      exact lt_of_lt_of_le ha (hMnon j)
    · intro a ha
      have hevent : ∀ᶠ j : ℕ in atTop,
          γ^j*M 0+A*p2e_convolution γ s j < a :=
        hupperLim.eventually (Iio_mem_nhds ha)
      filter_upwards [hevent] with j hj
      exact lt_of_le_of_lt (hiterReal j) hj
  have hiter (j : ℕ) : PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w (rad j) ≤
      ((γ^j:ℝ):EReal)*PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w rStar+
        ((C*F^α*rStar^q*p2e_convolution γ s j:ℝ):EReal) := by
    calc
      PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w (rad j) = (M j:EReal) := (hMspec j).symm
      _ ≤ ((γ^j*M 0+A*p2e_convolution γ s j:ℝ):EReal) :=
        EReal.coe_le_coe_iff.mpr (hiterReal j)
      _ = ((γ^j:ℝ):EReal)*PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w rStar+
          ((C*F^α*rStar^q*p2e_convolution γ s j:ℝ):EReal) := by
        rw [← hMbase]
        simp only [EReal.coe_add,EReal.coe_mul]
        dsimp [A]
  have htail (j k0 : ℕ) (_hk0 : k0 ≤ j) :
      (∑ k ∈ (Finset.range j).filter (fun k => k0 ≤ k),
        γ^(j-1-k)*(12:ℝ)^(-q*(k:ℝ))) ≤ (12:ℝ)^(-q*(k0:ℝ))/(1-γ) := by
    calc
      (∑ k ∈ (Finset.range j).filter (fun k => k0 ≤ k),
          γ^(j-1-k)*(12:ℝ)^(-q*(k:ℝ))) =
        ∑ k ∈ (Finset.range j).filter (fun k => k0 ≤ k), γ^(j-1-k)*s^k := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [hsPow k]
      _ ≤ s^k0/(1-γ) := p2e_weighted_tail_bound hγ.le hγ1 hs.1 hs.2 j k0 _hk0
      _ = (12:ℝ)^(-q*(k0:ℝ))/(1-γ) := by rw [hsPow k0]
  have hconvolutionLimit : Tendsto
      (fun j : ℕ => ∑ k ∈ Finset.range j,
        γ^(j-1-k)*(12:ℝ)^(-q*(k:ℝ))) atTop (𝓝 0) := by
    have heq : (fun j : ℕ => ∑ k ∈ Finset.range j,
        γ^(j-1-k)*(12:ℝ)^(-q*(k:ℝ))) =ᶠ[atTop] p2e_convolution γ s := by
      filter_upwards with j
      dsimp [p2e_convolution]
      apply Finset.sum_congr rfl
      intro k hk
      rw [hsPow k]
    exact Filter.Tendsto.congr' heq.symm hconvLim
  have hsourceRadius (r : ℝ) (hr : 0 < r) (hrr : r < r0) :
      ∃ M : ℝ, (M:EReal)=PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w r ∧ 0 ≤ M :=
    PParabolic.Elliptic.Internal.Comparison.exists_real_boundaryMaximum_from_source hn p ν hν D x0 r0 F w G hdata r hr hrr
  let m : ℝ → ℝ := fun r => if h : 0 < r ∧ r < r0 then
    Classical.choose (hsourceRadius r h.1 h.2) else 0
  have hmSpec (r : ℝ) (hr : 0 < r) (hrr : r < r0) :
      (m r:EReal)=PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w r := by
    dsimp [m]
    rw [dif_pos ⟨hr,hrr⟩]
    exact (Classical.choose_spec (hsourceRadius r hr hrr)).1
  have hmNon (r : ℝ) (hr : 0 < r) (hrr : r < r0) : 0 ≤ m r := by
    dsimp [m]
    rw [dif_pos ⟨hr,hrr⟩]
    exact (Classical.choose_spec (hsourceRadius r hr hrr)).2
  have hvalid : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), 0 < r ∧ r < r0 := by
    have hsmall : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), r < r0 :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (Iio_mem_nhds (show (0:ℝ) < r0 by linarith))
    filter_upwards [self_mem_nhdsWithin,hsmall] with r hr hrr
    exact ⟨hr,hrr⟩
  have hmLim : Tendsto m (𝓝[>] (0:ℝ)) (𝓝 0) := by
    refine tendsto_order.2 ⟨?_,?_⟩
    · intro a ha
      filter_upwards [hvalid] with r ⟨hr,hrr⟩
      exact lt_of_lt_of_le ha (hmNon r hr hrr)
    · intro a ha
      have hevent : ∀ᶠ j : ℕ in atTop, M j < a :=
        hMlim.eventually (Iio_mem_nhds ha)
      obtain ⟨j,hMj⟩ := hevent.exists
      have hsmall : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), r < rad j :=
        Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds (hrad j).1)
      filter_upwards [hvalid,hsmall] with r ⟨hr,hrr⟩ hrj
      have hmono := (PParabolic.Elliptic.Internal.Comparison.boundaryMaximum_exact_and_monotone hn p hp ν hν
        D x0 r0 F w G hdata).2 r (rad j) hr (le_of_lt hrj) (hradlt j)
      have hreal : m r ≤ M j := by
        apply EReal.coe_le_coe_iff.mp
        rw [hmSpec r hr hrr,hMspec j]
        exact hmono
      exact lt_of_le_of_lt hreal hMj
  have hboundaryLimit : Tendsto (PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w)
      (𝓝[>] (0:ℝ)) (𝓝 (0:EReal)) := by
    have hcoe : Tendsto (fun r : ℝ => (m r:EReal))
        (𝓝[>] (0:ℝ)) (𝓝 (0:EReal)) := by
      exact (EReal.tendsto_coe).2 hmLim
    have heq : (fun r : ℝ => (m r:EReal)) =ᶠ[𝓝[>] (0:ℝ)]
        PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w := by
      filter_upwards [hvalid] with r ⟨hr,hrr⟩
      exact hmSpec r hr hrr
    exact Filter.Tendsto.congr' heq hcoe
  refine ⟨?_,?_,?_,hboundaryLimit⟩
  · intro j
    have hmain := hiter j
    simpa [rad,q,α,p2e_convolution,hsPow] using hmain
  · intro j k0 hk0
    exact htail j k0 hk0
  · exact hconvolutionLimit

theorem _root_.PParabolic.Elliptic.Internal.Comparison.elliptic_zero_boundary_decay_from_original_data {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (ν : ℝ) (hν : 0 < ν) :
    ∃ γ C : ℝ, 0 < γ ∧ γ < 1 ∧ 0 ≤ C ∧
    ∀ (D : Set (PParabolic.Space n)) (x0 : PParabolic.Space n) (r0 F : ℝ)
      (w : PParabolic.Space n → ℝ) (G : PParabolic.Space n → PParabolic.HilbertVec n),
      PParabolic.Elliptic.Internal.Comparison.BoundaryDecayData p ν D x0 r0 F w G →
      (∀ r : ℝ, 0 < r → r < r0 →
        PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w (r/12) ≤ (γ : EReal)*PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w r +
          ((C*F^(1/(p.val-1))*r^(p.val/(p.val-1)) : ℝ) : EReal)) ∧
      Tendsto (PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨γ,C,hγ,hγ1,hC,hgeo⟩ :=
    Wiener.Comparison.elliptic_boundary_geometric_iteration hn p hp ν hν
  refine ⟨γ,C,hγ,hγ1,hC,?_⟩
  intro D x0 r0 F w G hdata
  have hr0 : 0 < r0 := by
    obtain ⟨_,_,_,hr0,_,_,_,_,_,_⟩ := hdata
    exact hr0
  refine ⟨?_,?_⟩
  · intro r hr hrr
    obtain ⟨hiter,_,_,_⟩ := hgeo D x0 r0 F w G hdata r hr hrr
    have hpowneg : (12:ℝ)^((-1:ℝ)) = 1/12 := by
      rw [Real.rpow_neg (by norm_num : 0 ≤ (12:ℝ)),Real.rpow_one]
      norm_num
    have hone : ∑ k ∈ Finset.range 1,
        γ^(1-1-k)*(12:ℝ)^(-(p.val/(p.val-1))*(k:ℝ)) = 1 := by
      simp
    have hstep := hiter 1
    rw [show ((1:ℕ):ℝ)=(1:ℝ) by norm_num,hpowneg] at hstep
    have hradius' : (1:ℝ)/12*r = r/12 := by ring
    rw [hradius'] at hstep
    simpa [hone,EReal.coe_mul,EReal.coe_add] using hstep
  · have hrStar : 0 < r0/2 := by linarith
    have hrStar0 : r0/2 < r0 := by linarith
    obtain ⟨_,_,_,hlim⟩ := hgeo D x0 r0 F w G hdata (r0/2) hrStar hrStar0
    exact hlim

end Wiener.Comparison
end
