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
import PParabolic.Regularity.Degenerate.Cold.ReverseHolderNumerics
import PParabolic.Regularity.Moser.Iteration.BoundedPowers
import PParabolic.Regularity.Degenerate.Cold.ReverseHolderCutoffs
import PParabolic.Regularity.Degenerate.Cold.ReverseHolderStep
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

/- A finite nonlinear iteration with explicit constants. -/
private theorem cold_finite_power_iteration (g A : ℝ) (hg : 1 < g) (hA : 1 ≤ A)
    (X : ℕ → ℝ) :
    ∀ N : ℕ, (∀ j : ℕ, j ≤ N → 0 ≤ X j) →
      (∀ j : ℕ, j < N → X (j+1) ≤ (A*X j)^g) →
      X N ≤ (A^N*X 0)^(g^N) := by
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hg0 : 0 ≤ g := (zero_lt_one.trans hg).le
  intro N
  induction N with
  | zero =>
      intro _ _
      simp only [pow_zero,one_mul,Real.rpow_one,le_refl]
  | succ N ih =>
      intro hX hstep
      have hN := ih (fun j hj => hX j (by omega)) (fun j hj => hstep j (by omega))
      have hgn : 1 ≤ g^N := one_le_pow₀ hg.le
      have hAA : A ≤ A^(g^N) := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hA hgn
      have hbase : 0 ≤ A^N*X 0 := mul_nonneg (pow_nonneg hA0 N) (hX 0 (by omega))
      calc
        X (N+1) ≤ (A*X N)^g := hstep N (by omega)
        _ ≤ (A*((A^N*X 0)^(g^N)))^g :=
          Real.rpow_le_rpow (mul_nonneg hA0 (hX N (by omega)))
            (mul_le_mul_of_nonneg_left hN hA0) hg0
        _ ≤ (A^(g^N)*((A^N*X 0)^(g^N)))^g :=
          Real.rpow_le_rpow (mul_nonneg hA0 (Real.rpow_nonneg hbase _))
            (mul_le_mul_of_nonneg_right hAA (Real.rpow_nonneg hbase _)) hg0
        _ = ((A*(A^N*X 0))^(g^N))^g := by rw [Real.mul_rpow hA0 hbase]
        _ = (A^(N+1)*X 0)^(g^(N+1)) := by
          rw [← Real.rpow_mul (mul_nonneg hA0 hbase),pow_succ]
          congr 1
          ring

/- Normalization absorbs the complete radius product. -/
private theorem cold_reverse_holder_normalized_step (d p g D B X Y : ℝ)
    (hd : 0 < d) (hB : 0 ≤ B) (hX : 0 ≤ X)
    (hbalance : D*g = D+p*g)
    (hstep : Y ≤ (B/d^p*X)^g) :
    d^(-D)*Y ≤ (B*(d^(-D)*X))^g := by
  have heq : d^(-D)*(B/d^p*X)^g = (B*(d^(-D)*X))^g := by
    have hleft : B/d^p*X = (B*X)*d^(-p) := by
      rw [Real.rpow_neg hd.le,div_eq_mul_inv]
      ring
    have hright : B*(d^(-D)*X) = (B*X)*d^(-D) := by ring
    rw [hleft,hright,Real.mul_rpow (mul_nonneg hB hX) (Real.rpow_nonneg hd.le _),
      Real.mul_rpow (mul_nonneg hB hX) (Real.rpow_nonneg hd.le _),
      ← Real.rpow_mul hd.le,← Real.rpow_mul hd.le]
    calc
      d^(-D)*((B*X)^g*d^(-p*g)) = (B*X)^g*(d^(-D)*d^(-p*g)) := by ring
      _ = (B*X)^g*d^(-D+-p*g) := by rw [← Real.rpow_add hd]
      _ = (B*X)^g*d^(-D*g) := by congr 2; linarith only [hbalance]
  exact (mul_le_mul_of_nonneg_left hstep (Real.rpow_nonneg hd.le _)).trans_eq heq

/- Every iteration cylinder stays in the original cylinder. -/
private theorem cold_iteration_radius_bounds (rho : ℝ) (hrho : rho < 2) (M j : ℕ)
    (hj : j ≤ M+1) :
    rho ≤ (2-(2-rho)*(1-(2 : ℝ)^(-(j : ℝ)))/(1-(2 : ℝ)^(-(M : ℝ)-1))) ∧
    (2-(2-rho)*(1-(2 : ℝ)^(-(j : ℝ)))/(1-(2 : ℝ)^(-(M : ℝ)-1))) ≤ 2 := by
  have hpowM : (2:ℝ)^(-(M:ℝ)-1) < 1 := by
    have hexp : -(M:ℝ)-1 < 0 := by linarith only [show (0:ℝ) ≤ M from Nat.cast_nonneg M]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hexp
  have hB : 0 < 1-(2:ℝ)^(-(M:ℝ)-1) := sub_pos.mpr hpowM
  have hjR : (j:ℝ) ≤ (M:ℝ)+1 := by exact_mod_cast hj
  have hpowlo : (2:ℝ)^(-(M:ℝ)-1) ≤ (2:ℝ)^(-(j:ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith only [hjR]
  have hpowhi : (2:ℝ)^(-(j:ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr (Nat.cast_nonneg j))
  have hratio0 : 0 ≤ (1-(2:ℝ)^(-(j:ℝ)))/(1-(2:ℝ)^(-(M:ℝ)-1)) :=
    div_nonneg (sub_nonneg.mpr hpowhi) hB.le
  have hratio1 : (1-(2:ℝ)^(-(j:ℝ)))/(1-(2:ℝ)^(-(M:ℝ)-1)) ≤ 1 := by
    apply (div_le_one hB).2
    linarith only [hpowlo]
  have hdelta : 0 ≤ 2-rho := by linarith only [hrho]
  constructor
  · have hm := mul_le_mul_of_nonneg_left hratio1 hdelta
    rw [← mul_div_assoc] at hm
    linarith only [hm]
  · have hm := mul_nonneg hdelta hratio0
    rw [← mul_div_assoc] at hm
    linarith only [hm]

/- Boundedness of the original function gives finite real moments. -/
private theorem cold_bounded_power_integrable {n : ℕ} (p : PParabolic.Exponent)
    {v : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hraw : PParabolic.IsWeakSupersolutionWith p
      (PParabolic.euclideanBall (n := n) 2 ×ˢ Ioo 0 ((2:ℝ)^p.val)) v G)
    {L : ℝ} (hrange : ∀ᵐ z ∂volume.restrict
      (PParabolic.euclideanBall (n := n) 2 ×ˢ Ioo 0 ((2:ℝ)^p.val)), 1 ≤ v z ∧ v z ≤ L)
    (R S q : ℝ) (hR : R ≤ 2) (hS : S ≤ (2:ℝ)^p.val) :
    IntegrableOn (fun z => (v z)^q) (PParabolic.euclideanBall (n := n) R ×ˢ Ioo 0 S) := by
  have hsub : PParabolic.euclideanBall (n := n) R ×ˢ Ioo 0 S ⊆
      PParabolic.euclideanBall (n := n) 2 ×ˢ Ioo 0 ((2:ℝ)^p.val) := by
    intro z hz
    exact ⟨lt_of_lt_of_le hz.1 hR,hz.2.1,hz.2.2.trans_le hS⟩
  have hm : volume.restrict (PParabolic.euclideanBall (n := n) R ×ˢ Ioo 0 S) ≤
      volume.restrict (PParabolic.euclideanBall (n := n) 2 ×ˢ Ioo 0 ((2:ℝ)^p.val)) :=
    Measure.restrict_mono hsub le_rfl
  let : IsFiniteMeasure (volume.restrict (PParabolic.euclideanBall (n := n) R ×ˢ Ioo 0 S)) :=
    isFiniteMeasure_restrict.mpr
      ((PParabolic.Analysis.isBounded_euclideanBall (n := n) R).prod
        (isCompact_Icc.isBounded.subset (Ioo_subset_Icc_self : Ioo (0:ℝ) S ⊆ Icc 0 S))).measure_lt_top.ne
  have hr : ∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall (n := n) R ×ˢ Ioo 0 S),
      1 ≤ v z ∧ v z ≤ L := ae_mono hm hrange
  exact PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.integrable_rpow_of_bounded (hraw.1.1.mono_measure hm)
    (hr.mono fun _ hz => hz.1) (hr.mono fun _ hz => hz.2)

private theorem cold_bounded_power_integral_nonneg {n : ℕ} (p : PParabolic.Exponent)
    {v : PParabolic.Space n × ℝ → ℝ} {L : ℝ}
    (hrange : ∀ᵐ z ∂volume.restrict
      (PParabolic.euclideanBall (n := n) 2 ×ˢ Ioo 0 ((2:ℝ)^p.val)), 1 ≤ v z ∧ v z ≤ L)
    (R S q : ℝ) (hR : R ≤ 2) (hS : S ≤ (2:ℝ)^p.val) :
    0 ≤ ∫ z in PParabolic.euclideanBall (n := n) R ×ˢ Ioo 0 S, (v z)^q := by
  have hsub : PParabolic.euclideanBall (n := n) R ×ˢ Ioo 0 S ⊆
      PParabolic.euclideanBall (n := n) 2 ×ˢ Ioo 0 ((2:ℝ)^p.val) := by
    intro z hz
    exact ⟨lt_of_lt_of_le hz.1 hR,hz.2.1,hz.2.2.trans_le hS⟩
  have hr : ∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall (n := n) R ×ˢ Ioo 0 S),
      1 ≤ v z ∧ v z ≤ L := ae_mono (Measure.restrict_mono hsub le_rfl) hrange
  apply integral_nonneg_of_ae
  filter_upwards [hr] with z hz
  exact Real.rpow_nonneg (zero_le_one.trans hz.1) _


theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_cold_reverse_holder_constant (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (q : ℝ)
    (hq0 : p.val-2 < q) (hq1 : q < p.val-1+p.val/n) (M : ℕ) :
    let gamma := 1+p.val/n
    let s := p.val-2+gamma^(-(M : ℝ)-1)*(q-p.val+2)
    ∃ C : ℝ, 0 < C ∧ ∀ rho : ℝ, 1 < rho → rho < 2 →
      ∀ (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p
        (PParabolic.euclideanBall (n := n) 2 ×ˢ Ioo 0 ((2 : ℝ)^p.val)) v G →
      PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp)
        (PParabolic.euclideanBall (n := n) 2) 0 ((2 : ℝ)^p.val) v G →
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldLocalL2Path (PParabolic.euclideanBall (n := n) 2) 0 ((2 : ℝ)^p.val) v →
      (∃ L : ℝ, ∀ᵐ z ∂volume.restrict
        (PParabolic.euclideanBall (n := n) 2 ×ˢ Ioo 0 ((2 : ℝ)^p.val)), 1 ≤ v z ∧ v z ≤ L) →
      IntegrableOn (fun z => (v z)^q) (PParabolic.euclideanBall (n := n) rho ×ˢ Ioo 0 (rho^p.val)) ∧
      IntegrableOn (fun z => (v z)^s) (PParabolic.euclideanBall (n := n) 2 ×ˢ Ioo 0 ((2 : ℝ)^p.val)) ∧
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldMoment v rho (rho^p.val) q)^(1/(q-p.val+2)) ≤
        (C/(2-rho)^((n : ℝ)+p.val)*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldMoment v 2 ((2 : ℝ)^p.val) s)^(1/(s-p.val+2)) := by
  dsimp only
  let g : ℝ := 1+p.val/n
  let s : ℝ := p.val-2+g^(-(M:ℝ)-1)*(q-p.val+2)
  let e0 : ℝ := -1+g^(-(M:ℝ)-1)*(q-p.val+2)
  let e : ℕ → ℝ := fun j => g^j*(e0+1)-1
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hg : 1 < g := by
    dsimp only [g]
    exact lt_add_of_pos_right 1 (div_pos p.pos hn0)
  have hg0 : 0 < g := zero_lt_one.trans hg
  have hs0 : 0 < s-p.val+2 := by
    have hpow := Real.rpow_pos_of_pos hg0 (-(M:ℝ)-1)
    have hq : 0 < q-p.val+2 := by linarith only [hq0]
    dsimp only [s]
    nlinarith only [mul_pos hpow hq]
  have hqpos : 0 < q-p.val+2 := by linarith only [hq0]
  have hgapq : 0 < p.val-1+p.val/n-q := by linarith only [hq1]
  let B : ℝ := 1/(s-p.val+2)*(g/(p.val-1+p.val/n-q))^p.val
  have hB : 0 < B := by dsimp only [B]; positivity
  obtain ⟨Cs,hCs,hstep⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_cold_reverse_holder_step_constant n hn p hp
  let A : ℝ := max 1 (Cs*(2:ℝ)^((M:ℝ)*p.val)*B)
  have hA : 1 ≤ A := le_max_left _ _
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hnum := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_reverse_holder_exponent_identities n hn p hp q hq0 hq1 M
  obtain ⟨hz,he,hconv,hseq,_,_⟩ := hnum
  change p.val-1+e 0 = s at hz
  change p.val-1+e (M+1) = q at he
  change g^(-(M:ℝ)-1)/(s-p.val+2) = 1/(q-p.val+2) at hconv
  change ∀ j : ℕ, j ≤ M → -1 < e j ∧ e j < 0 ∧
    p.val-1+p.val/n+g*e j = p.val-1+e (j+1) ∧
    1/((abs (e j))^p.val*(1+e j)) ≤ B at hseq
  refine ⟨A^(M+1),pow_pos hA0 _,?_⟩
  intro rho hrho hrho2 v G hraw hpaths hL2 hbound
  obtain ⟨L,hrange⟩ := hbound
  have hd : 0 < 2-rho := by linarith only [hrho2]
  have hd1 : 2-rho ≤ 1 := by linarith only [hrho]
  have hD : 0 < (n:ℝ)+p.val := add_pos hn0 p.pos
  have hbalance : ((n:ℝ)+p.val)*g = ((n:ℝ)+p.val)+p.val*g := by
    dsimp only [g]
    field_simp [hn0.ne']
  have hrad (j : ℕ) (hj : j ≤ M+1) :
      rho ≤ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldRadius rho M j ∧ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldRadius rho M j ≤ 2 :=
    Wiener.LocalEnergy.Degenerate.cold_iteration_radius_bounds rho hrho2 M j hj
  have ht (j : ℕ) (hj : j ≤ M+1) : (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldRadius rho M j)^p.val ≤ (2:ℝ)^p.val :=
    Real.rpow_le_rpow (by linarith only [(hrad j hj).1,hrho]) (hrad j hj).2 p.pos.le
  let I : ℕ → ℝ := fun j => PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldMoment v (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldRadius rho M j)
    ((PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldRadius rho M j)^p.val) (p.val-1+e j)
  have hI (j : ℕ) (hj : j ≤ M+1) : 0 ≤ I j :=
    Wiener.LocalEnergy.Degenerate.cold_bounded_power_integral_nonneg p hrange _ _ _ (hrad j hj).2 (ht j hj)
  have hi (j : ℕ) (hj : j ≤ M+1) :
      IntegrableOn (fun z => (v z)^(p.val-1+e j))
        (PParabolic.euclideanBall (n := n) (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldRadius rho M j) ×ˢ Ioo 0 ((PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldRadius rho M j)^p.val)) :=
    Wiener.LocalEnergy.Degenerate.cold_bounded_power_integrable p hraw hrange _ _ _ (hrad j hj).2 (ht j hj)
  have hrec (j : ℕ) (hj : j < M+1) :
      I (j+1) ≤ (A/(2-rho)^p.val*I j)^g := by
    have hjM : j ≤ M := by omega
    obtain ⟨hej0,hej1,hnext,hcoef⟩ := hseq j hjM
    have heplus : 0 < 1+e j := by linarith only [hej0]
    have hIj0 : 0 ≤ I j := hI j (by omega)
    have hsource := hstep rho hrho hrho2 M j hjM (e j) hej0 hej1 v G hraw hpaths hL2 ⟨L,hrange⟩
    change (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldMoment v (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldRadius rho M (j+1)) ((PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldRadius rho M (j+1))^p.val)
      (p.val-1+p.val/n+g*e j)) ≤ _ at hsource
    rw [hnext] at hsource
    have hjR : (j:ℝ) ≤ M := by exact_mod_cast hjM
    have hpow : (2:ℝ)^((j:ℝ)*p.val) ≤ (2:ℝ)^((M:ℝ)*p.val) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_right hjR p.pos.le)
    have hcoef0 : 0 ≤ 1/((abs (e j))^p.val*(1+e j)) := by positivity
    have hnumle : Cs*(2:ℝ)^((j:ℝ)*p.val)*(1/((abs (e j))^p.val*(1+e j))) ≤ A := by
      apply le_trans _ (le_max_right _ _)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hpow hCs.le) hcoef hcoef0 (by positivity)
    have hden : 0 < (abs (e j))^p.val*(1+e j) := by
      have heabs : 0 < abs (e j) := abs_pos.mpr (ne_of_lt hej1)
      positivity
    have hcoefeq : Cs*(2:ℝ)^((j:ℝ)*p.val)/
        ((abs (e j))^p.val*(1+e j)*(2-rho)^p.val) =
        (Cs*(2:ℝ)^((j:ℝ)*p.val)*(1/((abs (e j))^p.val*(1+e j))))/(2-rho)^p.val := by
      field_simp
    have hcoefle : Cs*(2:ℝ)^((j:ℝ)*p.val)/
        ((abs (e j))^p.val*(1+e j)*(2-rho)^p.val) ≤ A/(2-rho)^p.val := by
      rw [hcoefeq]
      exact div_le_div_of_nonneg_right hnumle (Real.rpow_nonneg hd.le _)
    exact hsource.trans (Real.rpow_le_rpow
      (mul_nonneg (div_nonneg (mul_nonneg hCs.le (Real.rpow_nonneg (by norm_num) _))
        (mul_nonneg hden.le (Real.rpow_nonneg hd.le _))) hIj0)
      (mul_le_mul_of_nonneg_right hcoefle (hI j (by omega))) hg0.le)
  let Z : ℕ → ℝ := fun j => (2-rho)^(-((n:ℝ)+p.val))*I j
  have hZ (j : ℕ) (hj : j ≤ M+1) : 0 ≤ Z j :=
    mul_nonneg (Real.rpow_nonneg hd.le _) (hI j hj)
  have hZrec (j : ℕ) (hj : j < M+1) : Z (j+1) ≤ (A*Z j)^g :=
    Wiener.LocalEnergy.Degenerate.cold_reverse_holder_normalized_step (2-rho) p.val g ((n:ℝ)+p.val) A (I j) (I (j+1))
      hd hA0.le (hI j (by omega)) hbalance (hrec j hj)
  have hiter := Wiener.LocalEnergy.Degenerate.cold_finite_power_iteration g A hg hA Z (M+1) hZ hZrec
  have hdpow : 1 ≤ (2-rho)^(-((n:ℝ)+p.val)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd hd1 (neg_nonpos.mpr hD.le)
  have hIZ : I (M+1) ≤ Z (M+1) := le_mul_of_one_le_left (hI (M+1) le_rfl) hdpow
  have hfinal := hIZ.trans hiter
  obtain ⟨_,_,hcut⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_cold_reverse_holder_cutoffs n hn p hp
  obtain ⟨hrad0,hradN,_⟩ := hcut rho hrho hrho2 M
  change PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldRadius rho M 0 = 2 at hrad0
  change PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldRadius rho M (M+1) = rho at hradN
  have hip0 := hi 0 (by omega)
  have hipN := hi (M+1) le_rfl
  rw [hrad0,hz] at hip0
  rw [hradN,he] at hipN
  refine ⟨hipN,hip0,?_⟩
  have hpowNeg : g^(-(M:ℝ)-1) = 1/g^(M+1) := by
    have hexp : -(M:ℝ)-1 = -((M+1:ℕ):ℝ) := by push_cast; ring
    rw [hexp,Real.rpow_neg hg0.le,Real.rpow_natCast,one_div]
  have hroot : g^(M+1)*(1/(q-p.val+2)) = 1/(s-p.val+2) := by
    rw [← hconv,hpowNeg]
    field_simp [pow_ne_zero _ hg0.ne',hs0.ne']
  have hI00 : 0 ≤ I 0 := hI 0 (by omega)
  have hbase : 0 ≤ A^(M+1)/(2-rho)^((n:ℝ)+p.val)*I 0 := by positivity
  have hbaseeq : A^(M+1)*Z 0 = A^(M+1)/(2-rho)^((n:ℝ)+p.val)*I 0 := by
    dsimp only [Z]
    rw [Real.rpow_neg hd.le]
    ring
  rw [hbaseeq] at hfinal
  have hrooted := Real.rpow_le_rpow (hI (M+1) le_rfl) hfinal (one_div_pos.mpr hqpos).le
  rw [← Real.rpow_mul hbase,hroot] at hrooted
  simpa only [I,hrad0,hradN,hz,he,s,g] using hrooted

end Wiener.LocalEnergy.Degenerate
