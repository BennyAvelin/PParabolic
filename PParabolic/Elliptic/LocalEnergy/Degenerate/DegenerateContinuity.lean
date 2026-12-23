/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Elliptic.LocalEnergy.Degenerate.FullBoundaryContinuity
public import PParabolic.Regularity.Degenerate.ForcedCenteredIteration
public import PParabolic.Regularity.Degenerate.TerminalContinuity
public import PParabolic.Regularity.Degenerate.ForcedOscillationConstruction
public import PParabolic.Regularity.Comparison.DegenerateStartingCylinder
import Mathlib.Tactic

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
open Wiener.Evolution Wiener.LocalEnergy.Weak Wiener.LocalEnergy.Degenerate

namespace Wiener.LocalEnergy.Degenerate

private theorem dcB_spatialLength_sub_triangle {n : ℕ} (x y z : PParabolic.Space n) :
    PParabolic.spatialLength (x-z)≤PParabolic.spatialLength (x-y)+PParabolic.spatialLength (y-z) := by
  simp only [PParabolic.Analysis.spatialLength_eq_norm]
  have hh := norm_add_le (PParabolic.HilbertVec.ofVecL n (x-y))
    (PParabolic.HilbertVec.ofVecL n (y-z))
  rw [← map_add,sub_add_sub_cancel] at hh
  exact hh

private theorem forced_height_sequence_le {p : PParabolic.Exponent}
    (K θ σ R ω : ℝ) (hK : 1<K) (hθ : 0<θ) (hσ : 0<σ)
    (hscale : K*θ^(2-p.val)*σ^p.val≤1) (hR : 0<R) (hω : 0<ω) :
    ∀ j : ℕ,
      K*(θ^j*ω)^(2-p.val)*(σ^j*R)^p.val≤K*ω^(2-p.val)*R^p.val := by
  let ρ : ℝ := θ^(2-p.val)*σ^p.val
  let Rj : ℕ→ℝ := fun j=>σ^j*R
  let ωj : ℕ→ℝ := fun j=>θ^j*ω
  let Hj : ℕ→ℝ := fun j=>K*(ωj j)^(2-p.val)*(Rj j)^p.val
  have hKpos : 0<K := by linarith
  have hρpos : 0<ρ := by dsimp [ρ]; positivity
  have hKρ : K*ρ≤1 := by simpa only [ρ,mul_assoc] using hscale
  have hρlt : ρ<1 := by
    by_contra hnot
    have hρone : 1≤ρ := le_of_not_gt hnot
    have hmul := mul_le_mul_of_nonneg_left hρone hKpos.le
    dsimp [ρ] at hmul
    nlinarith [hKρ,hK]
  have hRpos (j : ℕ) : 0<Rj j := by
    dsimp [Rj]
    exact mul_pos (pow_pos hσ j) hR
  have hωpos (j : ℕ) : 0<ωj j := by
    dsimp [ωj]
    exact mul_pos (pow_pos hθ j) hω
  have hRrec (j : ℕ) : Rj (j+1)=σ*Rj j := by
    dsimp [Rj]
    rw [pow_succ]
    ring
  have hωrec (j : ℕ) : ωj (j+1)=θ*ωj j := by
    dsimp [ωj]
    rw [pow_succ]
    ring
  have hHrec (j : ℕ) : Hj (j+1)=Hj j*ρ := by
    dsimp [Hj]
    rw [hωrec,hRrec]
    rw [Real.mul_rpow hθ.le (hωpos j).le,
      Real.mul_rpow hσ.le (hRpos j).le]
    dsimp [ρ]
    ring
  have hH0 : Hj 0=K*ω^(2-p.val)*R^p.val := by simp [Hj,Rj,ωj]
  have hHpos (j : ℕ) : 0<Hj j := by
    dsimp [Hj]
    exact mul_pos (mul_pos hKpos (Real.rpow_pos_of_pos (hωpos j) _))
      (Real.rpow_pos_of_pos (hRpos j) _)
  have hHle (j : ℕ) : Hj j≤Hj 0 := by
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
        rw [hHrec]
        exact (mul_le_of_le_one_right (hHpos j).le hρlt.le).trans ih
  intro j
  rw [←hH0]
  exact hHle j

private theorem ballTorsion_radial_small_near_boundary {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (R F : ℝ) (hR : 0 < R) (hF : 0 ≤ F) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x : PParabolic.Space n, PParabolic.spatialLength x ≤ R → R-PParabolic.spatialLength x < δ →
        PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion p R F x < ε := by
  intro ε hε
  let α : ℝ := p.val/(p.val-1)
  have hα : 0 < α := by
    dsimp [α]
    exact div_pos p.pos (sub_pos.mpr p.one_lt)
  let A : ℝ := PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.ballTorsionConstant n p * F^(1/(p.val-1))
  have hA : 0 ≤ A := by
    dsimp [A]
    exact mul_nonneg (PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.ballTorsionConstant_pos hn p).le
      (Real.rpow_nonneg hF _)
  by_cases hAzero : A = 0
  · refine ⟨1,by norm_num,?_⟩
    intro x hx hgap
    have hform : PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion p R F x = A*(R^α-PParabolic.spatialLength x^α) := by
      simp [PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion,A,α]
    rw [hform,hAzero]
    simpa using hε
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hAzero)
    have htol : 0 < ε/(A+1) := div_pos hε (by positivity)
    have hpowcont : Continuous (fun r : ℝ => r^α) :=
      Real.continuous_rpow_const hα.le
    have hpowUC : UniformContinuousOn (fun r : ℝ => r^α) (Icc 0 R) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hpowcont.continuousOn
    obtain ⟨δ,hδ,hclose⟩ :=
      Metric.uniformContinuousOn_iff.mp hpowUC (ε/(A+1)) htol
    refine ⟨δ,hδ,?_⟩
    intro x hx hgap
    let r : ℝ := PParabolic.spatialLength x
    have hr0 : 0 ≤ r := by
      dsimp [r]
      rw [PParabolic.Analysis.spatialLength_eq_norm]
      exact norm_nonneg _
    have hrR : r ≤ R := by simpa [r] using hx
    have hrclose : dist r R < δ := by
      rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hrR)]
      simpa [r] using hgap
    have hpowdist : dist (r^α) (R^α) < ε/(A+1) :=
      hclose r ⟨hr0,hrR⟩ R ⟨hR.le,le_rfl⟩ hrclose
    have hpowdiff : |R^α-r^α| < ε/(A+1) := by
      simpa [Real.dist_eq,abs_sub_comm] using hpowdist
    have hform : PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion p R F x = A*(R^α-r^α) := by
      simp [PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion,A,α,r]
    rw [hform]
    have hrad : 0 ≤ R^α-r^α :=
      sub_nonneg.mpr (Real.rpow_le_rpow hr0 hrR hα.le)
    calc
      A*(R^α-r^α) ≤ A*|R^α-r^α| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hA
      _ < A*(ε/(A+1)) := mul_lt_mul_of_pos_left hpowdiff hApos
      _ < ε := by
        rw [div_eq_mul_inv]
        have hfrac : A/(A+1) < 1 := (div_lt_one (by positivity)).2 (by linarith)
        calc
          A*(ε/(A+1)) = ε*(A/(A+1)) := by ring
          _ < ε*1 := mul_lt_mul_of_pos_left hfrac hε
          _ = ε := by ring

private theorem exists_parameter_starting_scale {n : ℕ}
    (p : PParabolic.Exponent) (hp : 2 < p.val) (R0 L F M K cf : ℝ)
    (hR0 : 0 < R0) (hL : 0 < L) (hF : 0 ≤ F) (hM : 0 ≤ M)
    (hK : 0 < K) (hcf : 0 < cf) (rCap : ℝ) (hrCap : 0 < rCap) :
    ∃ R ω : ℝ, 0 < R ∧ R ≤ rCap ∧ 0 < ω ∧ F*R^p.val ≤ cf*ω^(p.val-1) ∧
      2*M ≤ ω ∧ K*ω^(2-p.val)*R^p.val < L/2 := by
  let t : ℝ := L/2
  have ht : t ∈ Ioo 0 L := by
    dsimp [t]
    constructor <;> linarith
  have hx : (0 : PParabolic.Space n) ∈ PParabolic.euclideanBall R0 := by
    change PParabolic.spatialLength (0 : PParabolic.Space n) < R0
    simpa [PParabolic.Analysis.spatialLength_eq_norm] using hR0
  have hu0 : ∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall R0 ×ˢ Ioo 0 L),
      |(fun _ : PParabolic.Space n × ℝ => (0:ℝ)) z| ≤ M := by
    filter_upwards with z
    simp only [abs_zero]
    exact hM
  obtain ⟨R₀,ω,hR₀',hω,_hcompact,_hball,hforce,hamp,hH,hinterval,_htops⟩ :=
    PParabolic.Regularity.Internal.Comparison.exists_degenerate_starting_cylinder p hp R0 0 L F K cf M
      hR0 hF hK hcf hM 0 hx t ht (fun _ => 0) hu0
  let R := min R₀ rCap
  have hRpos : 0 < R := lt_min hR₀' hrCap
  have hRle : R ≤ R₀ := min_le_left _ _
  have hRcap : R ≤ rCap := min_le_right _ _
  have hpow : R^p.val ≤ R₀^p.val :=
    Real.rpow_le_rpow hRpos.le hRle p.pos.le
  have hforce' : F*R^p.val ≤ cf*ω^(p.val-1) := by
    exact le_trans (mul_le_mul_of_nonneg_left hpow hF) hforce
  have hHle : K*ω^(2-p.val)*R^p.val ≤ K*ω^(2-p.val)*R₀^p.val :=
    mul_le_mul_of_nonneg_left hpow (by positivity)
  have hTop : t+K*ω^(2-p.val)*R₀^p.val < L := by
    have hmem := hinterval ⟨by linarith [hH],le_rfl⟩
    simpa only [Set.mem_Ioo] using hmem.2
  refine ⟨R,ω,hRpos,hRcap,hω,hforce',hamp,?_⟩
  dsimp [t] at hTop
  linarith

private noncomputable def subtypeRawValue {X : Type*} (S : Set X)
    (f : S → ℝ) (x : X) : ℝ := by
  classical
  exact if hx : x ∈ S then f ⟨x,hx⟩ else 0

private theorem continuousOn_subtypeRawValue {X : Type*} [TopologicalSpace X]
    (S : Set X) (f : S → ℝ) (hf : Continuous f) :
    ContinuousOn (subtypeRawValue S f) S := by
  rw [continuousOn_iff_continuous_domRestrict]
  convert hf using 1
  ext z
  simp [subtypeRawValue]

private theorem subtypeRawValue_ae_eq {n : ℕ}
    (U : Set (PParabolic.Space n × ℝ)) (hU : MeasurableSet U)
    (f : U → ℝ) (g : PParabolic.Space n × ℝ → ℝ)
    (hfg : ∀ᵐ z ∂volume.restrict U,
      ∀ hz : z ∈ U, f ⟨z,hz⟩ = g z) :
    subtypeRawValue U f =ᵐ[volume.restrict U] g := by
  filter_upwards [hfg,ae_restrict_mem hU] with z hz hzU
  simpa [subtypeRawValue,hzU] using hz hzU

private theorem pointwise_interval_from_ae {n : ℕ}
    {U Q : Set (PParabolic.Space n × ℝ)} (hQopen : IsOpen Q) (hQsub : Q ⊆ U)
    (v : U → ℝ) (hv : Continuous v)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hvae : subtypeRawValue U v =ᵐ[volume.restrict U] u) (lo hi : ℝ)
    (hbound : ∀ᵐ z ∂volume.restrict Q, lo ≤ u z ∧ u z ≤ hi) :
    ∀ z ∈ Q, lo ≤ subtypeRawValue U v z ∧ subtypeRawValue U v z ≤ hi := by
  have hvraw : ContinuousOn (subtypeRawValue U v) U :=
    continuousOn_subtypeRawValue U v hv
  have hupperAE : ∀ᵐ z ∂volume.restrict Q, subtypeRawValue U v z ≤ hi := by
    filter_upwards
      [ae_mono (Measure.restrict_mono hQsub le_rfl) hvae,hbound] with z heq hz
    rw [heq]
    exact hz.2
  have hlowerAE : ∀ᵐ z ∂volume.restrict Q, -(subtypeRawValue U v z) ≤ -lo := by
    filter_upwards
      [ae_mono (Measure.restrict_mono hQsub le_rfl) hvae,hbound] with z heq hz
    rw [heq]
    linarith [hz.1]
  have hupper := PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.le_on_open_of_ae
    (μ := volume) hQopen (hvraw.mono hQsub) hupperAE
  have hlower := PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.le_on_open_of_ae
    (μ := volume) hQopen ((hvraw.neg).mono hQsub) hlowerAE
  intro z hz
  have hu := hupper z hz
  have hl := hlower z hz
  have hlow : lo ≤ subtypeRawValue U v z := neg_le_neg_iff.mp hl
  exact ⟨hlow,hu⟩

private theorem interval_bound_on_closure {X : Type*} [TopologicalSpace X]
    (f : X → ℝ) (hf : Continuous f) (A : Set X) (lo hi : ℝ)
    (hA : ∀ x ∈ A, lo ≤ f x ∧ f x ≤ hi) {x : X} (hx : x ∈ closure A) :
    lo ≤ f x ∧ f x ≤ hi := by
  let I : Set X := {y | f y ∈ Icc lo hi}
  have hclosed : IsClosed I := isClosed_Icc.preimage hf
  have hsub : A ⊆ I := by
    intro y hy
    exact hA y hy
  have hclosure : closure A ⊆ I := closure_minimal hsub hclosed
  exact hclosure hx

private theorem terminal_packet_center_mem_closure {n : ℕ}
    (D : Set (PParabolic.Space n)) (x y : PParabolic.Space n) (b T r H : ℝ)
    (hy : y ∈ closure D) (hysp : y∈PParabolic.Regularity.LocalEnergy.Hot.spatialBall x r)
    (hbH : b < T-H) (hH : 0<H) :
    let C : Set (PParabolic.Space n×ℝ) := closure D ×ˢ Icc b T
    (⟨(y,T), ⟨hy, ⟨le_of_lt (lt_trans hbH (by linarith [hH])), le_rfl⟩⟩⟩ : C) ∈
      closure {q : C | q.1 ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall x r ×ˢ Ioo (T-H) T} := by
  dsimp only
  let qtop : closure D ×ˢ Icc b T :=
    ⟨(y,T),⟨hy,⟨le_of_lt (lt_trans hbH (by linarith [hH])),le_rfl⟩⟩⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  let s : ℝ := min (H/2) (ε/2)
  have hs : 0<s := by
    dsimp [s]
    exact lt_min (by linarith) (by linarith)
  have hsH : s<H := by
    have hle : s≤H/2 := by dsimp [s]; exact min_le_left _ _
    linarith
  have hsε : s<ε := by
    have hle : s≤ε/2 := by dsimp [s]; exact min_le_right _ _
    linarith
  let q : closure D ×ˢ Icc b T :=
    ⟨(y,T-s),⟨hy,⟨le_of_lt (by linarith [hbH,hsH]),by linarith [hs.le]⟩⟩⟩
  have hqpacket : q.1 ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall x r ×ˢ Ioo (T-H) T := by
    refine ⟨?_,?_⟩
    · simpa only [PParabolic.Regularity.LocalEnergy.Hot.spatialBall,Set.mem_ofPred_eq] using hysp
    · constructor <;> dsimp [q] <;> linarith
  have htimeDist : dist (T-s) T=s := by
    rw [Real.dist_eq,abs_of_nonpos (by linarith [hs.le])]
    ring
  have hdist' : dist q qtop<ε := by
    calc
      dist q qtop = max (dist y y) (dist (T-s) T) := by
        simp [Subtype.dist_eq,Prod.dist_eq,q,qtop]
      _ = max 0 s := by rw [dist_self,htimeDist]
      _ < ε := (max_lt_iff).2 ⟨by positivity,hsε⟩
  have hdist : dist qtop q<ε := by simpa only [dist_comm] using hdist'
  exact ⟨q,hqpacket,Metric.mem_ball.mpr hdist⟩

private abbrev closedDegenerateCylinder (n : ℕ) (R0 b T : ℝ) :=
  closure (PParabolic.euclideanBall (n:=n) R0)×ˢIcc b T

private theorem dcB_spatialBall_self {n : ℕ} (x : PParabolic.Space n) (r : ℝ)
    (hr : 0<r) : x∈PParabolic.Regularity.LocalEnergy.Hot.spatialBall x r := by
  change PParabolic.spatialLength (x-x)<r
  have hzero : PParabolic.spatialLength (x-x)=0 := by simp [PParabolic.Analysis.spatialLength_eq_norm]
  rw [hzero]
  exact hr

private theorem dcB_spatialBall_of_length {n : ℕ} (x y : PParabolic.Space n) (r : ℝ)
    (h : PParabolic.spatialLength (y-x)<r) : y∈PParabolic.Regularity.LocalEnergy.Hot.spatialBall x r := by
  change PParabolic.spatialLength (y-x)<r
  exact h

private theorem dcB_real_interval_pair {a b lo hi ε : ℝ}
    (ha : lo≤a) (ha' : a≤hi) (hb : lo≤b) (hb' : b≤hi)
    (hwidth : hi-lo<ε) : |a-b|<ε := by
  have hdiff : |a-b|≤hi-lo := by
    rw [abs_le]
    constructor <;> linarith
  exact lt_of_le_of_lt hdiff hwidth

private theorem dcB_uniform_pairwise_from_packets
    {n : ℕ} (p : PParabolic.Exponent) (R0 b T F Fplus ε δrad τrad τtime δ : ℝ)
    (hε : 0<ε) (hF : 0≤F) (hFplusEq : Fplus=F)
    (hδrad : 0<δrad) (hτradEq : τrad=δrad/2) (hτtime : 0<τtime)
    (hτtimeFormula : τtime=ε/(16*(Fplus+1)))
    (Cnorm δbspace δbtime δispace δitime δtspace δttime δi δt HI0 HIj HTj : ℝ)
    (jI jT : ℕ) (KI θI σI RI KT θT σT RT ωI ωT : ℝ)
    (hCnorm : 0≤Cnorm) (hδ : 0<δ)
    (hCnormEq : Cnorm=‖PParabolic.HilbertVec.ofVecL n‖)
    (hδbspaceFormula : δbspace=δrad/(4*(Cnorm+1)))
    (hδbtimeFormula : δbtime≤τtime)
    (hδispaceFormula : δispace=4*(σI^jI*RI)/(Cnorm+1))
    (hδitimeFormula : δitime=HIj/4)
    (hδtspaceFormula : δtspace=4*(σT^jT*RT)/(Cnorm+1))
    (hδttimeFormula : δttime=HTj/4)
    (hδbspace : δ≤δbspace) (hδbtime : δ≤δbtime)
    (hδi : δ≤δi) (hδt : δ≤δt)
    (hδispace : δi≤δispace) (hδitime : δi≤δitime)
    (hδHI0 : δi≤HI0/4) (hδtspace : δt≤δtspace) (hδttime : δt≤δttime)
    (hσI : 0<σI) (hσIlt : σI<1) (hRI : 0<RI)
    (hσT : 0<σT) (hRT : 0<RT)
    (hHIjDef : HIj=KI*(θI^jI*ωI)^(2-p.val)*(σI^jI*RI)^p.val)
    (hHTjDef : HTj=KT*(θT^jT*ωT)^(2-p.val)*(σT^jT*RT)^p.val)
    (_hHIj : 0<HIj) (_hHTj : 0<HTj) (hHIterm : HI0<HTj/4)
    (hwidthI : θI^jI*ωI<ε/8) (hwidthT : θT^jT*ωT<ε/8)
    (V : closedDegenerateCylinder n R0 b T → ℝ)
    (hVbound : ∀ q, |V q|≤min (PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion p R0 F q.1.1) (F*(q.1.2-b)))
    (hDclosure : ∀ q : closedDegenerateCylinder n R0 b T,
      PParabolic.spatialLength q.1.1≤R0)
    (hRad : ∀ x : PParabolic.Space n, PParabolic.spatialLength x≤R0 → R0-PParabolic.spatialLength x<δrad →
      PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion p R0 Fplus x<ε/8)
    (hcenter : ∀ (x : PParabolic.Space n) (t : ℝ),
      τrad≤R0-PParabolic.spatialLength x → τtime≤t-b → HI0/2≤T-t →
      ∃ lo hi : ℕ→ℝ,
        (∀ j, hi j-lo j=θI^j*ωI) ∧
        ∀ j (q : closedDegenerateCylinder n R0 b T),
          q.1∈PParabolic.Regularity.LocalEnergy.Hot.spatialBall x (8*(σI^j*RI))×ˢ
            Ioo (t-KI*(θI^j*ωI)^(2-p.val)*(σI^j*RI)^p.val/2)
                (t+KI*(θI^j*ωI)^(2-p.val)*(σI^j*RI)^p.val/2) →
          lo j≤V q ∧ V q≤hi j)
    (hterminal : ∀ (x : PParabolic.Space n), τrad≤R0-PParabolic.spatialLength x →
      ∃ lo hi : ℕ→ℝ,
        (∀ j, hi j-lo j=θT^j*ωT) ∧
        ∀ j (q : closedDegenerateCylinder n R0 b T),
          q.1.1∈PParabolic.Regularity.LocalEnergy.Hot.spatialBall x (8*(σT^j*RT)) →
          T-KT*(θT^j*ωT)^(2-p.val)*(σT^j*RT)^p.val<q.1.2 →
          q.1.2≤T → lo j≤V q ∧ V q≤hi j) :
    ∀ q q' : closedDegenerateCylinder n R0 b T,
      dist q q'<δ → |V q-V q'|<ε := by
  intro q q' hdist
  have hδbspace' : δ≤δbspace := hδbspace
  have hδbtime' : δ≤δbtime := hδbtime
  have hδi' : δ≤δi := hδi
  have hδt' : δ≤δt := hδt
  have hδispace' : δi≤δispace := hδispace
  have hδitime' : δi≤δitime := hδitime
  have hδHI0' : δi≤HI0/4 := hδHI0
  have hδtspace' : δt≤δtspace := hδtspace
  have hδttime' : δt≤δttime := hδttime
  have hFplus : 0≤Fplus := by rw [hFplusEq]; exact hF
  have hFplusRatio : Fplus/(Fplus+1)<1 := by
    apply (div_lt_one (by positivity)).2
    linarith
  have hsmallBoundary (z : closedDegenerateCylinder n R0 b T)
      (hnear : R0-PParabolic.spatialLength z.1.1<δrad ∨ z.1.2-b<2*τtime) :
      |V z|<ε/8 := by
    rcases hnear with hside | hbottom
    · have htor := hRad z.1.1 (hDclosure z) hside
      have htor' : PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion p R0 F z.1.1<ε/8 := by
        simpa [hFplusEq] using htor
      have hVtor : |V z|≤PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion p R0 F z.1.1 :=
        (hVbound z).trans (min_le_left _ _)
      exact lt_of_le_of_lt hVtor htor'
    · have hgap0 : 0≤z.1.2-b := sub_nonneg.mpr z.2.2.1
      have htime : F*(z.1.2-b)<ε/8 := by
        have hmul : F*(z.1.2-b)≤F*(2*τtime) :=
          mul_le_mul_of_nonneg_left hbottom.le hF
        calc
          F*(z.1.2-b)≤F*(2*τtime) := hmul
          _=ε/8*(Fplus/(Fplus+1)) := by
            rw [←hFplusEq, hτtimeFormula]
            have hden : Fplus+1≠0 := by positivity
            field_simp [hden]
            ring
          _<ε/8 := by
            calc
              ε/8*(Fplus/(Fplus+1)) < ε/8*1 :=
                mul_lt_mul_of_pos_left hFplusRatio (by positivity : 0<ε/8)
              _=ε/8 := by ring
      have hVtime : |V z|≤F*(z.1.2-b) := (hVbound z).trans (min_le_right _ _)
      exact lt_of_le_of_lt hVtime htime
  have hspaceCoord (z w : closedDegenerateCylinder n R0 b T) :
      dist z.1.1 w.1.1≤dist z w := by
    calc
      dist z.1.1 w.1.1≤dist z.1 w.1 := by rw [Prod.dist_eq]; exact le_max_left _ _
      _=dist z w := by rw [Subtype.dist_eq]
  have htimeCoord (z w : closedDegenerateCylinder n R0 b T) :
      dist z.1.2 w.1.2≤dist z w := by
    calc
      dist z.1.2 w.1.2≤dist z.1 w.1 := by rw [Prod.dist_eq]; exact le_max_right _ _
      _=dist z w := by rw [Subtype.dist_eq]
  have hspatialNorm (z w : closedDegenerateCylinder n R0 b T) :
      PParabolic.spatialLength (z.1.1-w.1.1)≤Cnorm*dist z.1.1 w.1.1 := by
    rw [PParabolic.Analysis.spatialLength_eq_norm, ← PParabolic.HilbertVec.ofVecL_apply, hCnormEq, dist_eq_norm]
    exact (PParabolic.HilbertVec.ofVecL n).le_opNorm (z.1.1-w.1.1)
  have hratioC : Cnorm/(Cnorm+1)≤1 := by
    apply (div_le_one (by positivity)).2
    linarith [hCnorm]
  have hmoveB (z w : closedDegenerateCylinder n R0 b T) (hd : dist z w<δ) :
      PParabolic.spatialLength (z.1.1-w.1.1)≤δrad/4 := by
    have hcoord := hspaceCoord z w
    calc
      PParabolic.spatialLength (z.1.1-w.1.1)≤Cnorm*dist z.1.1 w.1.1 := hspatialNorm z w
      _≤Cnorm*dist z w := mul_le_mul_of_nonneg_left hcoord hCnorm
      _≤Cnorm*δbspace := mul_le_mul_of_nonneg_left (hd.trans_le hδbspace').le hCnorm
      _=δrad/4*(Cnorm/(Cnorm+1)) := by
        rw [hδbspaceFormula]
        field_simp
      _≤δrad/4 := by
        have hmul := mul_le_mul_of_nonneg_left hratioC (show 0≤δrad/4 by positivity)
        simpa using hmul
  have hradialTransfer (z w : closedDegenerateCylinder n R0 b T)
      (hd : dist z w<δ) (hz : R0-PParabolic.spatialLength z.1.1<τrad) :
      R0-PParabolic.spatialLength w.1.1<δrad := by
    have htri : PParabolic.spatialLength z.1.1≤
        PParabolic.spatialLength (z.1.1-w.1.1)+PParabolic.spatialLength w.1.1 := by
      simpa only [sub_zero] using dcB_spatialLength_sub_triangle z.1.1 w.1.1 0
    have hmove := hmoveB z w hd
    have hgap : R0-PParabolic.spatialLength w.1.1≤
        (R0-PParabolic.spatialLength z.1.1)+δrad/4 := by linarith [htri,hmove]
    rw [hτradEq] at hz
    linarith [hgap,hδrad]
  have htimeTransfer (z w : closedDegenerateCylinder n R0 b T)
      (hd : dist z w<δ) (hz : z.1.2-b<τtime) : w.1.2-b<2*τtime := by
    have hcoord := htimeCoord z w
    have hdistTime : |z.1.2-w.1.2|<τtime := by
      have hlt : dist z.1.2 w.1.2<τtime :=
        lt_of_le_of_lt hcoord (lt_of_lt_of_le hd (hδbtime'.trans hδbtimeFormula))
      simpa only [Real.dist_eq] using hlt
    have hdistSwap : |w.1.2-z.1.2|<τtime := by
      simpa only [abs_sub_comm] using hdistTime
    have hmove : w.1.2-z.1.2<τtime := (abs_lt.mp hdistSwap).2
    linarith [z.2.2.1]
  have hboundaryModulus (z w : closedDegenerateCylinder n R0 b T)
      (hz : R0-PParabolic.spatialLength z.1.1<τrad ∨ z.1.2-b<τtime)
      (hd : dist z w<δ) : |V z-V w|<ε := by
    have hsmallz : |V z|<ε/8 := by
      rcases hz with hside | hbottom
      · exact hsmallBoundary z (Or.inl (lt_of_lt_of_le hside (by rw [hτradEq]; linarith [hδrad])))
      · exact hsmallBoundary z (Or.inr (lt_trans hbottom (by linarith [hτtime])))
    have hsmallw : |V w|<ε/8 := by
      rcases hz with hside | hbottom
      · exact hsmallBoundary w (Or.inl (hradialTransfer z w hd hside))
      · exact hsmallBoundary w (Or.inr (htimeTransfer z w hd hbottom))
    calc
      |V z-V w|=|V z + -(V w)| := by rw [sub_eq_add_neg]
      _≤|V z|+|V w| := by simpa only [abs_neg] using abs_add_le (V z) (-(V w))
      _<ε/8+ε/8 := add_lt_add hsmallz hsmallw
      _<ε := by linarith
  by_cases hqNear : R0-PParabolic.spatialLength q.1.1<τrad ∨ q.1.2-b<τtime
  · rcases hqNear with hqside | hqbottom
    · exact hboundaryModulus q q' (Or.inl hqside) hdist
    · exact hboundaryModulus q q' (Or.inr hqbottom) hdist
  · by_cases hq'Near : R0-PParabolic.spatialLength q'.1.1<τrad ∨ q'.1.2-b<τtime
    · rcases hq'Near with hq'side | hq'bottom
      · have hsymm : dist q' q<δ := by simpa only [dist_comm] using hdist
        simpa only [abs_sub_comm] using hboundaryModulus q' q (Or.inl hq'side) hsymm
      · have hsymm : dist q' q<δ := by simpa only [dist_comm] using hdist
        simpa only [abs_sub_comm] using hboundaryModulus q' q (Or.inr hq'bottom) hsymm
    · have hqrad : τrad≤R0-PParabolic.spatialLength q.1.1 :=
        le_of_not_gt (fun h => hqNear (Or.inl h))
      have hqtime : τtime≤q.1.2-b :=
        le_of_not_gt (fun h => hqNear (Or.inr h))
      by_cases hinterior : HI0/2≤T-q.1.2
      · obtain ⟨lo,hi,hwidth,hvalue⟩ := hcenter q.1.1 q.1.2 hqrad hqtime hinterior
        have hqspace := dcB_spatialBall_self q.1.1
          (8*(σI^jI*RI)) (mul_pos (by norm_num) (mul_pos (pow_pos hσI jI) hRI))
        have hqtimeI : q.1.2∈Ioo (q.1.2-HIj/2) (q.1.2+HIj/2) := by
          rw [mem_Ioo]
          constructor <;> linarith [_hHIj]
        have hqQ : q.1∈PParabolic.Regularity.LocalEnergy.Hot.spatialBall q.1.1 (8*(σI^jI*RI))×ˢ
            Ioo (q.1.2-HIj/2) (q.1.2+HIj/2) := ⟨hqspace,hqtimeI⟩
        have hmoveI : PParabolic.spatialLength (q'.1.1-q.1.1)≤4*(σI^jI*RI) := by
          have hcoord := hspaceCoord q q'
          have hratio : Cnorm*δispace≤4*(σI^jI*RI) := by
            calc
              Cnorm*δispace=4*(σI^jI*RI)*(Cnorm/(Cnorm+1)) := by
                rw [hδispaceFormula]
                field_simp
              _≤4*(σI^jI*RI) :=
                by
                  have hmul := mul_le_mul_of_nonneg_left hratioC
                    (show 0≤4*(σI^jI*RI) by positivity)
                  simpa using hmul
          calc
            PParabolic.spatialLength (q'.1.1-q.1.1)≤Cnorm*dist q'.1.1 q.1.1 := hspatialNorm q' q
            _≤Cnorm*dist q' q := mul_le_mul_of_nonneg_left (hspaceCoord q' q) hCnorm
            _=Cnorm*dist q q' := by rw [dist_comm]
            _≤Cnorm*δispace :=
              mul_le_mul_of_nonneg_left (hdist.trans_le (hδi'.trans hδispace')).le hCnorm
            _≤4*(σI^jI*RI) := hratio
        have hq'spaceLen : PParabolic.spatialLength (q'.1.1-q.1.1)<8*(σI^jI*RI) := by
          have hradpos : 0<σI^jI*RI := mul_pos (pow_pos hσI jI) hRI
          linarith [hmoveI]
        have hq'space := dcB_spatialBall_of_length q.1.1 q'.1.1
          (8*(σI^jI*RI)) hq'spaceLen
        have htimeI : |q'.1.2-q.1.2|<HIj/2 := by
          have hcoord := htimeCoord q q'
          have hlt : dist q.1.2 q'.1.2<δitime :=
            lt_of_le_of_lt hcoord (hdist.trans_le (hδi'.trans hδitime'))
          have hlt' : dist q'.1.2 q.1.2<HIj/4 := by
            have hlt'0 : dist q.1.2 q'.1.2<HIj/4 := by
              simpa [hδitimeFormula] using hlt
            simpa only [dist_comm] using hlt'0
          have habs : |q'.1.2-q.1.2|<HIj/4 := by
            simpa only [Real.dist_eq] using hlt'
          linarith [_hHIj]
        have hq'time : q'.1.2∈Ioo (q.1.2-HIj/2) (q.1.2+HIj/2) := by
          rw [mem_Ioo]
          rw [abs_lt] at htimeI
          constructor <;> linarith
        have hq'Q : q'.1∈PParabolic.Regularity.LocalEnergy.Hot.spatialBall q.1.1 (8*(σI^jI*RI))×ˢ
            Ioo (q.1.2-HIj/2) (q.1.2+HIj/2) := ⟨hq'space,hq'time⟩
        have hqQ' : q.1∈PParabolic.Regularity.LocalEnergy.Hot.spatialBall q.1.1 (8*(σI^jI*RI))×ˢ
            Ioo (q.1.2-KI*(θI^jI*ωI)^(2-p.val)*(σI^jI*RI)^p.val/2)
                (q.1.2+KI*(θI^jI*ωI)^(2-p.val)*(σI^jI*RI)^p.val/2) := by
          simpa [hHIjDef] using hqQ
        have hq'Q' : q'.1∈PParabolic.Regularity.LocalEnergy.Hot.spatialBall q.1.1 (8*(σI^jI*RI))×ˢ
            Ioo (q.1.2-KI*(θI^jI*ωI)^(2-p.val)*(σI^jI*RI)^p.val/2)
                (q.1.2+KI*(θI^jI*ωI)^(2-p.val)*(σI^jI*RI)^p.val/2) := by
          simpa [hHIjDef] using hq'Q
        have hqval := hvalue jI q hqQ'
        have hq'val := hvalue jI q' hq'Q'
        exact dcB_real_interval_pair hqval.1 hqval.2 hq'val.1 hq'val.2
          (by rw [hwidth]; linarith [hwidthI,hε])
      · have hqNearTop : T-q.1.2<HTj := by
          have hhalf : HI0/2<HTj/8 := by linarith [hHIterm]
          linarith
        obtain ⟨lo,hi,hwidth,hvalue⟩ := hterminal q.1.1 hqrad
        have hmoveT : PParabolic.spatialLength (q'.1.1-q.1.1)≤4*(σT^jT*RT) := by
          have hcoord := hspaceCoord q q'
          have hratio : Cnorm*δtspace≤4*(σT^jT*RT) := by
            calc
              Cnorm*δtspace=4*(σT^jT*RT)*(Cnorm/(Cnorm+1)) := by
                rw [hδtspaceFormula]
                field_simp
              _≤4*(σT^jT*RT) := by
                have hmul := mul_le_mul_of_nonneg_left hratioC
                  (show 0≤4*(σT^jT*RT) by positivity)
                simpa using hmul
          calc
            PParabolic.spatialLength (q'.1.1-q.1.1)≤Cnorm*dist q'.1.1 q.1.1 := hspatialNorm q' q
            _≤Cnorm*dist q' q := mul_le_mul_of_nonneg_left (hspaceCoord q' q) hCnorm
            _=Cnorm*dist q q' := by rw [dist_comm]
            _≤Cnorm*δtspace :=
              mul_le_mul_of_nonneg_left (hdist.trans_le (hδt'.trans hδtspace')).le hCnorm
            _≤4*(σT^jT*RT) := hratio
        have hqsp := dcB_spatialBall_self q.1.1 (8*(σT^jT*RT))
          (mul_pos (by norm_num) (mul_pos (pow_pos hσT jT) hRT))
        have hq'topgap : T-q'.1.2<HTj := by
          have hcoord := htimeCoord q q'
          have hδttimeTop : δt≤HTj/4 := by simpa [hδttimeFormula] using hδttime
          have hlt : dist q.1.2 q'.1.2<HTj/4 :=
            lt_of_le_of_lt hcoord (hdist.trans_le (hδt'.trans hδttimeTop))
          have htimeMove : |q.1.2-q'.1.2|<HTj/4 := by
            simpa only [Real.dist_eq] using hlt
          have htimeGap : T-q'.1.2≤(T-q.1.2)+|q.1.2-q'.1.2| := by
            have hmove : q.1.2-q'.1.2≤|q.1.2-q'.1.2| := le_abs_self _
            linarith
          have hquarter : HI0/2<HTj/8 := by linarith [hHIterm]
          linarith [htimeGap,hqNearTop,htimeMove,_hHTj]
        have hqtopgap : q.1.2≤T := q.2.2.2
        have hqLower : T-KT*(θT^jT*ωT)^(2-p.val)*(σT^jT*RT)^p.val<q.1.2 := by
          rw [← hHTjDef]
          linarith [hqNearTop]
        have hqval := hvalue jT q hqsp hqLower hqtopgap
        have hq'spaceLen : PParabolic.spatialLength (q'.1.1-q.1.1)<8*(σT^jT*RT) := by
          have hradpos : 0<σT^jT*RT := mul_pos (pow_pos hσT jT) hRT
          linarith [hmoveT]
        have hq'sp := dcB_spatialBall_of_length q.1.1 q'.1.1
          (8*(σT^jT*RT)) hq'spaceLen
        have hq'top : q'.1.2≤T := q'.2.2.2
        have hq'Lower : T-KT*(θT^jT*ωT)^(2-p.val)*(σT^jT*RT)^p.val<q'.1.2 := by
          rw [← hHTjDef]
          linarith [hq'topgap]
        have hq'val := hvalue jT q' hq'sp hq'Lower hq'top
        exact dcB_real_interval_pair hqval.1 hqval.2 hq'val.1 hq'val.2
          (by rw [hwidth]; linarith [hwidthT,hε])

/-- The bounded forced solution has one common modulus controlled by the
source parameters and the interior, terminal, and boundary estimates on its
original data. -/
private theorem exists_degenerate_full_closed_cylinder_uniform_modulus
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (R0 L F M : ℝ) (hR0 : 0 < R0) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ b T : ℝ, (hTL : T-b=L) → (hbt : b<T) →
    ∀ (u f : PParabolic.Space n×ℝ→ℝ) (G : PParabolic.Space n×ℝ→PParabolic.HilbertVec n),
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall R0) b T u G →
      AEStronglyMeasurable f (volume.restrict (PParabolic.euclideanBall R0×ˢIoo b T)) →
      (∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall R0×ˢIoo b T), |f z|≤F) →
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.euclideanBall R0×ˢIoo b T),
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val)
          (volume.restrict (PParabolic.euclideanBall R0×ˢIoo b T)) ∧
        Integrable (fun z=>f z*φ.val z)
          (volume.restrict (PParabolic.euclideanBall R0×ˢIoo b T)) ∧
        (∫ z,PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z ∂volume.restrict
            (PParabolic.euclideanBall R0×ˢIoo b T))=
          ∫ z,f z*φ.val z ∂volume.restrict (PParabolic.euclideanBall R0×ˢIoo b T)) →
      (∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall R0×ˢIoo b T), |u z|≤M) →
      (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R0) b T) →
      (a : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall R0)
        (PParabolic.Analysis.isBounded_euclideanBall R0)) →
      (du : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall R0)
        (PParabolic.Analysis.isBounded_euclideanBall R0)) →
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p (PParabolic.Analysis.isOpen_euclideanBall R0)
        (PParabolic.Analysis.isBounded_euclideanBall R0) (PParabolic.Elliptic.LocalEnergy.Degenerate.two_lt_implies_energy_embedding hp)
        (fun x t _=>f (x,t.val)) P a du →
      P (PParabolic.FunctionSpaces.Evolution.initialTime hbt)=0 →
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x=>u (x,t.val))=ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R0)]
          (P.interior t : PParabolic.Space n→ℝ)) →
      ∃ V : (closure (PParabolic.euclideanBall (n:=n) R0)×ˢIcc b T)→ℝ,
        Continuous V ∧
        (∀ q, |V q|≤min (PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion p R0 F q.1.1) (F*(q.1.2-b))) ∧
        (∀ q, q.1.1∉PParabolic.euclideanBall R0 ∨ q.1.2=b→V q=0) ∧
        (∀ ε' : ℝ, 0<ε'→∃ δx δt : ℝ, 0<δx∧0<δt∧
          ∀ q : closure (PParabolic.euclideanBall (n:=n) R0)×ˢIcc b T,
            ((∃ y,y∈frontier (PParabolic.euclideanBall (n:=n) R0)∧dist q.1.1 y<δx)∨
              q.1.2-b<δt)→
              |min (PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion p R0 F q.1.1) (F*(q.1.2-b))|<ε') ∧
        (∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall R0×ˢIoo b T),
          ∀ hz : z∈PParabolic.euclideanBall R0×ˢIoo b T,
            V ⟨z,⟨subset_closure hz.1,⟨hz.2.1.le,hz.2.2.le⟩⟩⟩=u z) ∧
        ∀ q q' : closure (PParabolic.euclideanBall (n:=n) R0)×ˢIcc b T,
          dist q q'<δ→|V q-V q'|<ε := by
  intro ε hε
  by_cases hL : 0<L
  ·
    let Fplus : ℝ := max F 0
    let Mplus : ℝ := max M 0
    have hFplus : 0≤Fplus := le_max_right _ _
    have hMplus : 0≤Mplus := le_max_right _ _
    obtain ⟨δrad,hδrad,hRad⟩ :=
      ballTorsion_radial_small_near_boundary hn p R0 Fplus hR0 hFplus
        (ε/8) (by linarith)
    let τrad : ℝ := δrad/2
    let τtime : ℝ := ε/(16*(Fplus+1))
    have hτrad : 0<τrad := by dsimp [τrad]; positivity
    have hτtime : 0<τtime := by dsimp [τtime]; positivity
    obtain ⟨KI,cfI,θI,σI,hKI,hcfI,hθI,hσI,hscaleI,hforceScaleI,_hqI,hcore⟩ :=
      PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_degenerate_forced_centered_oscillation_neighborhoods
        hn p hp
    obtain ⟨KT,cfT,θT,εT,hKT,hcfT,hθT,hεT,hθeqT,hstepT⟩ :=
      PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_degenerate_fixed_top_oscillation_exhaustion hn p hp
    obtain ⟨σT,_qT,hσT,h8σT,hscaleT,hforceScaleT,_hqT⟩ :=
      PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_degenerate_forced_iteration_scales
        hp hθT.1 hθT.2 hKT
    obtain ⟨RT,ωT,hRT,hRTcap,hωT,hforceT,hampT,hHTbound⟩ :=
      exists_parameter_starting_scale (n:=n) p hp (1:ℝ) L Fplus Mplus KT cfT
        (by norm_num) hL hFplus hMplus (by linarith) hcfT
        (τrad/16) (by positivity)
    let HT0 : ℝ := KT*ωT^(2-p.val)*RT^p.val
    let HT : ℝ := KT*(θT^0*ωT)^(2-p.val)*(σT^0*RT)^p.val
    have hHT0 : 0<HT0 := by dsimp [HT0]; positivity
    have hHTlt : HT0<L/2 := by simpa [HT0] using hHTbound
    have hHTall (j : ℕ) :
        KT*(θT^j*ωT)^(2-p.val)*(σT^j*RT)^p.val≤HT0 := by
      simpa [HT0] using forced_height_sequence_le KT θT σT RT ωT
        hKT hθT.1 hσT hscaleT hRT hωT j
    have hθTpow : Tendsto (fun j : ℕ => θT^j*ωT) atTop (𝓝 0) := by
      simpa [mul_comm] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hθT.1.le hθT.2).mul_const ωT
    obtain ⟨jT,hjT⟩ :=
      (hθTpow.eventually (gt_mem_nhds (by linarith : (0:ℝ)<ε/8))).exists
    let HTj : ℝ := KT*(θT^jT*ωT)^(2-p.val)*(σT^jT*RT)^p.val
    have hHTj : 0<HTj := by
      dsimp [HTj]
      exact mul_pos (mul_pos (by linarith [hKT])
        (Real.rpow_pos_of_pos (mul_pos (pow_pos hθT.1 jT) hωT) _))
        (Real.rpow_pos_of_pos (mul_pos (pow_pos hσT jT) hRT) _)
    have hwidthT : θT^jT*ωT<ε/8 := by simpa using hjT
    let μI : ℝ := min (min (τrad/2) (τtime/2)) (HTj/4)
    have hμI : 0<μI := by
      dsimp [μI]
      exact lt_min (lt_min (by positivity) (by positivity)) (by positivity)
    obtain ⟨RI,ωI,hRI,hRIcap,hωI,hforceI,hampI,hHIbound⟩ :=
      exists_parameter_starting_scale (n:=n) p hp (1:ℝ) (2*μI) Fplus Mplus KI cfI
        (by norm_num) (by positivity) hFplus hMplus (by linarith) hcfI
        (τrad/16) (by positivity)
    let HI0 : ℝ := KI*ωI^(2-p.val)*RI^p.val
    have hHI0 : 0<HI0 := by dsimp [HI0]; positivity
    have hHIall (j : ℕ) :
        KI*(θI^j*ωI)^(2-p.val)*(σI^j*RI)^p.val≤HI0 := by
      simpa [HI0] using forced_height_sequence_le KI θI σI RI ωI
        hKI hθI.1 hσI.1 hscaleI hRI hωI j
    have hHIlt : HI0<μI := by simpa [HI0] using hHIbound
    have hHIrad : HI0<τrad/2 :=
      lt_of_lt_of_le hHIlt ((min_le_left _ _).trans (min_le_left _ _))
    have hHIbottom : HI0<τtime/2 :=
      lt_of_lt_of_le hHIlt ((min_le_left _ _).trans (min_le_right _ _))
    have hHIterm : HI0<HTj/4 := lt_of_lt_of_le hHIlt (min_le_right _ _)
    have hθIpow : Tendsto (fun j : ℕ => θI^j*ωI) atTop (𝓝 0) := by
      simpa [mul_comm] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hθI.1.le hθI.2).mul_const ωI
    obtain ⟨jI,hjI⟩ :=
      (hθIpow.eventually (gt_mem_nhds (by linarith : (0:ℝ)<ε/8))).exists
    have hwidthI : θI^jI*ωI<ε/8 := by simpa using hjI
    let HIj : ℝ := KI*(θI^jI*ωI)^(2-p.val)*(σI^jI*RI)^p.val
    have hHIj : 0<HIj := by
      dsimp [HIj]
      exact mul_pos (mul_pos (by linarith [hKI])
        (Real.rpow_pos_of_pos (mul_pos (pow_pos hθI.1 jI) hωI) _))
        (Real.rpow_pos_of_pos (mul_pos (pow_pos hσI.1 jI) hRI) _)
    let Cnorm : ℝ := ‖PParabolic.HilbertVec.ofVecL n‖
    have hCnorm : 0≤Cnorm := norm_nonneg _
    let δbspace : ℝ := δrad/(4*(Cnorm+1))
    let δbtime : ℝ := τtime
    let δispace : ℝ := 4*(σI^jI*RI)/(Cnorm+1)
    let δitime : ℝ := HIj/4
    let δtspace : ℝ := 4*(σT^jT*RT)/(Cnorm+1)
    let δttime : ℝ := HTj/4
    let δi : ℝ := min (min δispace δitime) (HI0/4)
    let δt : ℝ := min δtspace δttime
    let δ : ℝ := min (min δbspace δbtime) (min δi δt)
    have hδbspace : 0<δbspace := by dsimp [δbspace]; positivity
    have hδispace : 0<δispace := by
      dsimp [δispace]
      exact div_pos (mul_pos (by norm_num) (mul_pos (pow_pos hσI.1 jI) hRI))
        (by positivity)
    have hδitime : 0<δitime := by dsimp [δitime]; positivity
    have hδtspace : 0<δtspace := by
      dsimp [δtspace]
      exact div_pos (mul_pos (by norm_num) (mul_pos (pow_pos hσT jT) hRT))
        (by positivity)
    have hδttime : 0<δttime := by dsimp [δttime]; positivity
    have hδi : 0<δi := by dsimp [δi]; positivity
    have hδt : 0<δt := by dsimp [δt]; positivity
    have hδ : 0<δ := by dsimp [δ]; positivity
    refine ⟨δ,hδ,?_⟩
    intro b T hTL hbt u f G hEnergy hfmeas hfBound heq huBound P a du hEvolution hzero hRep
    obtain ⟨V,hV,hVbound,hVzero,hVdecay,hVae⟩ :=
      PParabolic.IsWeakForcedSolution.continuous_closure
        hn p hp R0 b T F hR0 hbt u f G hEnergy hfmeas hfBound heq M huBound
        P a du hEvolution hzero hRep
    let D : Set (PParabolic.Space n) := PParabolic.euclideanBall R0
    let U : Set (PParabolic.Space n×ℝ) := D×ˢIoo b T
    have hUopen : IsOpen U := by
      simpa [U,D] using (PParabolic.Analysis.isOpen_euclideanBall R0).prod isOpen_Ioo
    have hUpos : 0<volume U := by
      apply hUopen.measure_pos volume
      refine ⟨(0,(b+T)/2),?_⟩
      constructor
      · change PParabolic.spatialLength (0:PParabolic.Space n)<R0
        simpa [PParabolic.Analysis.spatialLength_eq_norm] using hR0
      · constructor <;> linarith
    have hUmeasure_ne : volume.restrict U≠0 := by
      intro hzero'
      have hz : (volume.restrict U) Set.univ=0 := by simp [hzero']
      have hz' : volume U=0 := by simpa using hz
      exact (ne_of_gt hUpos) hz'
    let : NeZero (volume.restrict U) := ⟨hUmeasure_ne⟩
    have hfBoundU : ∀ᵐ z ∂volume.restrict U, |f z|≤F := by
      simpa [U,D] using hfBound
    have huBoundU : ∀ᵐ z ∂volume.restrict U, |u z|≤M := by
      simpa [U,D] using huBound
    obtain ⟨zf,hzf⟩ := hfBoundU.exists
    have hF : 0≤F := (abs_nonneg (f zf)).trans hzf
    obtain ⟨zu,hzu⟩ := huBoundU.exists
    have hM : 0≤M := (abs_nonneg (u zu)).trans hzu
    have hFplusEq : Fplus=F := by dsimp [Fplus]; exact max_eq_left hF
    have hMplusEq : Mplus=M := by dsimp [Mplus]; exact max_eq_left hM
    have hbottomTglobal : b<T-HT0 := by linarith [hTL,hHTlt]
    let C : Set (PParabolic.Space n×ℝ) := closure D×ˢIcc b T
    let incl : U→C := fun z =>
      ⟨z.1,⟨subset_closure z.2.1,⟨z.2.2.1.le,z.2.2.2.le⟩⟩⟩
    have hincl : Continuous incl := by
      exact continuous_subtype_val.subtype_mk (fun z =>
        ⟨subset_closure z.2.1,⟨z.2.2.1.le,z.2.2.2.le⟩⟩)
    let vU : U→ℝ := fun z => V (incl z)
    have hvU : Continuous vU := hV.comp hincl
    have hvUae : ∀ᵐ z ∂volume.restrict U,
        ∀ hz : z∈U, vU ⟨z,hz⟩=u z := by
      simpa [U,D,C,incl,vU] using hVae
    have hvRawAE : subtypeRawValue U vU=ᵐ[volume.restrict U] u :=
      subtypeRawValue_ae_eq U hUopen.measurableSet vU u hvUae
    have hrawValue (w : C) (hw : w.1∈U) :
        subtypeRawValue U vU w.1=V w := by
      have hmap : incl ⟨w.1,hw⟩=w := Subtype.ext rfl
      simp [subtypeRawValue,hw,vU,hmap]
    have hforceT' : F*RT^p.val≤cfT*ωT^(p.val-1) := by
      simpa [hFplusEq] using hforceT
    have hampT' : 2*M≤ωT := by simpa [hMplusEq] using hampT
    have hforceI' : F*RI^p.val≤cfI*ωI^(p.val-1) := by
      simpa [hFplusEq] using hforceI
    have hampI' : 2*M≤ωI := by simpa [hMplusEq] using hampI
    have hspatialLengthCont : Continuous (PParabolic.spatialLength : PParabolic.Space n→ℝ) := by
      have hnorm : Continuous (fun x : PParabolic.Space n => ‖PParabolic.HilbertVec.ofVecL n x‖) :=
        (PParabolic.HilbertVec.ofVecL n).continuous.norm
      have heq : (fun x : PParabolic.Space n => PParabolic.spatialLength x)=
          (fun x=>‖PParabolic.HilbertVec.ofVecL n x‖) := by
        funext x
        rw [PParabolic.HilbertVec.ofVecL_apply,PParabolic.Analysis.spatialLength_eq_norm]
      change Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x)
      rw [heq]
      exact hnorm
    have hDclosure : closure D⊆{x : PParabolic.Space n | PParabolic.spatialLength x≤R0} := by
      have hDb : D⊆{x : PParabolic.Space n | PParabolic.spatialLength x≤R0} := by
        intro x hx
        exact (show PParabolic.spatialLength x<R0 from hx).le
      exact closure_minimal hDb (isClosed_Iic.preimage hspatialLengthCont)
    have hterminalAt (x : PParabolic.Space n)
        (hxgap : τrad≤R0-PParabolic.spatialLength x) :
        ∃ lo hi : ℕ→ℝ, ∃ c : ℝ,
          (∀ j, hi j-lo j=θT^j*ωT) ∧
          (∀ j, ∀ᵐ z ∂volume.restrict
            (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x (8*(σT^j*RT))×ˢ
              Ioo (T-KT*(θT^j*ωT)^(2-p.val)*(σT^j*RT)^p.val) T),
            lo j≤u z ∧ u z≤hi j) ∧
          (∀ j, lo j≤c ∧ c≤hi j) := by
      have hxD : x∈D := by
        change PParabolic.spatialLength x<R0
        have hgapPos := sub_pos.mpr hτrad
        linarith [hxgap]
      let B : Set (PParabolic.Space n) := PParabolic.Regularity.LocalEnergy.Hot.spatialBall x (8*RT)
      let Q0 : Set (PParabolic.Space n×ℝ) := B×ˢIoo (T-HT0) T
      have hBsub : B⊆D := by
        intro y hy
        have hylen : PParabolic.spatialLength (y-x)<8*RT := by
          simpa only [B,PParabolic.Regularity.LocalEnergy.Hot.spatialBall,Set.mem_ofPred_eq] using hy
        have htri : PParabolic.spatialLength y≤PParabolic.spatialLength (y-x)+PParabolic.spatialLength x := by
          simpa only [sub_zero] using dcB_spatialLength_sub_triangle y x 0
        change PParabolic.spatialLength y<R0
        calc
          PParabolic.spatialLength y≤PParabolic.spatialLength (y-x)+PParabolic.spatialLength x := htri
          _<8*RT+PParabolic.spatialLength x := by linarith
          _≤τrad/2+PParabolic.spatialLength x := by
            have hcap : 8*RT≤τrad/2 := by linarith [hRTcap]
            linarith
          _<R0 := by linarith [hxgap]
      have hbottomT : b<T-HT0 := by linarith [hTL,hHTlt]
      have hQ0sub : Q0⊆U := by
        intro z hz
        exact ⟨hBsub hz.1,⟨hbottomT.trans hz.2.1,hz.2.2⟩⟩
      have hEnergy0 : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p B (T-HT0) T u G :=
        (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict (h := hEnergy) hBsub (fun _ ht => ⟨hbottomT.trans ht.1,ht.2⟩))
      have hfmeas0 : AEStronglyMeasurable f (volume.restrict Q0) :=
        hfmeas.mono_measure (Measure.restrict_mono hQ0sub le_rfl)
      have hfBound0 : ∀ᵐ z ∂volume.restrict Q0, |f z|≤F :=
        ae_mono (Measure.restrict_mono hQ0sub le_rfl) hfBoundU
      have huBound0 : ∀ᵐ z ∂volume.restrict Q0, |u z|≤M :=
        ae_mono (Measure.restrict_mono hQ0sub le_rfl) huBoundU
      have heq0 := PParabolic.Regularity.Internal.LocalEnergy.Weak.forced_equation_restrict_tests hQ0sub heq
      obtain ⟨lo,hi,c,hgap',hbounds,hpair,hCauchy,hmid,hcmem⟩ :=
        PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_degenerate_terminal_interval_packet_of_fixed_top_step
          hp KT cfT θT εT σT hKT hcfT hθT hεT hθeqT hσT h8σT hscaleT
          hforceScaleT hstepT x RT ωT F M T hRT hωT hF hM hampT' hforceT'
          u f G hEnergy0 hfmeas0 hfBound0 heq0 huBound0
      exact ⟨lo,hi,c,hgap',hbounds,hcmem⟩
    have hcenterAt (x : PParabolic.Space n) (t : ℝ)
        (hxgap : τrad≤R0-PParabolic.spatialLength x)
        (htgap : τtime≤t-b) (httop : HI0/2≤T-t) :
        ∃ lo hi : ℕ→ℝ, ∃ c : ℝ,
          (∀ j, hi j-lo j=θI^j*ωI) ∧
          (∀ j, ∀ᵐ z ∂volume.restrict
            (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x (8*(σI^j*RI))×ˢ
              Ioo (t-KI*(θI^j*ωI)^(2-p.val)*(σI^j*RI)^p.val/2)
                  (t+KI*(θI^j*ωI)^(2-p.val)*(σI^j*RI)^p.val/2)),
            lo j≤u z ∧ u z≤hi j) ∧
          (∀ j, lo j≤c ∧ c≤hi j) := by
      have hxD : x∈D := by
        change PParabolic.spatialLength x<R0
        have hgapPos := sub_pos.mpr hτrad
        linarith [hxgap]
      let B : Set (PParabolic.Space n) := PParabolic.Regularity.LocalEnergy.Hot.spatialBall x (8*RI)
      let U0 : Set (PParabolic.Space n×ℝ) := B×ˢIoo (t-HI0) (t+HI0/2)
      have hBsub : B⊆D := by
        intro y hy
        have hylen : PParabolic.spatialLength (y-x)<8*RI := by
          simpa only [B,PParabolic.Regularity.LocalEnergy.Hot.spatialBall,Set.mem_ofPred_eq] using hy
        have htri : PParabolic.spatialLength y≤PParabolic.spatialLength (y-x)+PParabolic.spatialLength x := by
          simpa only [sub_zero] using dcB_spatialLength_sub_triangle y x 0
        change PParabolic.spatialLength y<R0
        calc
          PParabolic.spatialLength y≤PParabolic.spatialLength (y-x)+PParabolic.spatialLength x := htri
          _<8*RI+PParabolic.spatialLength x := by linarith
          _≤τrad/2+PParabolic.spatialLength x := by
            have hcap : 8*RI≤τrad/2 := by linarith [hRIcap]
            linarith
          _<R0 := by linarith [hxgap]
      have hbottomI : b<t-HI0 := by linarith [htgap,hHIbottom]
      have htopI : t+HI0/2≤T := by linarith [httop]
      have hU0sub : U0⊆U := by
        intro z hz
        exact ⟨hBsub hz.1,⟨hbottomI.trans hz.2.1,lt_of_lt_of_le hz.2.2 htopI⟩⟩
      have hEnergy0 : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p B (t-HI0) (t+HI0/2) u G :=
        (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict (h := hEnergy) hBsub (fun _ ht =>
          ⟨hbottomI.trans ht.1,lt_of_lt_of_le ht.2 htopI⟩))
      have hfmeas0 : AEStronglyMeasurable f (volume.restrict U0) :=
        hfmeas.mono_measure (Measure.restrict_mono hU0sub le_rfl)
      have hfBound0 : ∀ᵐ z ∂volume.restrict U0, |f z|≤F :=
        ae_mono (Measure.restrict_mono hU0sub le_rfl) hfBoundU
      have huBound0 : ∀ᵐ z ∂volume.restrict U0, |u z|≤M :=
        ae_mono (Measure.restrict_mono hU0sub le_rfl) huBoundU
      have heq0 := PParabolic.Regularity.Internal.LocalEnergy.Weak.forced_equation_restrict_tests hU0sub heq
      obtain ⟨lo,hi,c,hgap',hbounds,hpair,hCauchy,hmid,hcmem,hRlim,hHlim⟩ :=
        hcore x t RI ωI F M hRI hωI hF hM hampI' hforceI'
          u f G hEnergy0 hfmeas0 hfBound0 heq0 huBound0
      exact ⟨lo,hi,c,hgap',hbounds,hcmem⟩
    have hterminalScope (x : PParabolic.Space n) (hxgap : τrad≤R0-PParabolic.spatialLength x)
        (j : ℕ) :
        PParabolic.Regularity.LocalEnergy.Hot.spatialBall x (8*(σT^j*RT))×ˢ
          Ioo (T-KT*(θT^j*ωT)^(2-p.val)*(σT^j*RT)^p.val) T⊆U := by
      let Hj : ℝ := KT*(θT^j*ωT)^(2-p.val)*(σT^j*RT)^p.val
      have hσTlt : σT<1 := by
        have hsmall0 : 1*σT<8*σT :=
          mul_lt_mul_of_pos_right (by norm_num : (1:ℝ)<8) hσT
        have hsmall : σT<8*σT := by simpa using hsmall0
        exact hsmall.trans h8σT
      have hsig : σT^j≤1 := pow_le_one₀ hσT.le hσTlt.le
      have hradle : 8*(σT^j*RT)≤τrad/2 := by
        calc
          8*(σT^j*RT)≤8*RT := by
            calc
              8*(σT^j*RT) ≤ 8*(1*RT) := mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hsig hRT.le) (by norm_num)
              _ = 8*RT := by ring
          _≤τrad/2 := by
            calc
              8*RT≤8*(τrad/16) :=
                mul_le_mul_of_nonneg_left hRTcap (by norm_num)
              _=τrad/2 := by ring
      have hheight : Hj≤HT0 := by simpa [Hj] using hHTall j
      have hbottom : b<T-Hj := by linarith [hbottomTglobal]
      intro z hz
      rcases hz with ⟨hzx,hzt⟩
      have hzx' : PParabolic.spatialLength (z.1-x)<8*(σT^j*RT) := by
        simpa only [PParabolic.Regularity.LocalEnergy.Hot.spatialBall,Set.mem_ofPred_eq] using hzx
      have htri : PParabolic.spatialLength z.1≤PParabolic.spatialLength (z.1-x)+PParabolic.spatialLength x := by
        simpa only [sub_zero] using dcB_spatialLength_sub_triangle z.1 x 0
      have hspace : z.1∈D := by
        change PParabolic.spatialLength z.1<R0
        calc
          PParabolic.spatialLength z.1≤PParabolic.spatialLength (z.1-x)+PParabolic.spatialLength x := htri
          _<8*(σT^j*RT)+PParabolic.spatialLength x := by linarith
          _≤τrad/2+PParabolic.spatialLength x := by linarith
          _<R0 := by linarith [hxgap]
      change z.1∈D∧z.2∈Ioo b T
      exact ⟨hspace,⟨hbottom.trans hzt.1,hzt.2⟩⟩
    have hcenterScope (x : PParabolic.Space n) (t : ℝ)
        (hxgap : τrad≤R0-PParabolic.spatialLength x)
        (htgap : τtime≤t-b) (httop : HI0/2≤T-t) (j : ℕ) :
        PParabolic.Regularity.LocalEnergy.Hot.spatialBall x (8*(σI^j*RI))×ˢ
          Ioo (t-KI*(θI^j*ωI)^(2-p.val)*(σI^j*RI)^p.val/2)
              (t+KI*(θI^j*ωI)^(2-p.val)*(σI^j*RI)^p.val/2)⊆U := by
      let Hj : ℝ := KI*(θI^j*ωI)^(2-p.val)*(σI^j*RI)^p.val
      have hσIlt : σI<1 := by linarith [hσI.2]
      have hsig : σI^j≤1 := pow_le_one₀ hσI.1.le hσIlt.le
      have hradle : 8*(σI^j*RI)≤τrad/2 := by
        calc
          8*(σI^j*RI)≤8*RI := by
            calc
              8*(σI^j*RI) ≤ 8*(1*RI) := mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hsig hRI.le) (by norm_num)
              _ = 8*RI := by ring
          _≤τrad/2 := by
            calc
              8*RI≤8*(τrad/16) :=
                mul_le_mul_of_nonneg_left hRIcap (by norm_num)
              _=τrad/2 := by ring
      have hheight : Hj≤HI0 := by simpa [Hj] using hHIall j
      have hbottom : b<t-HI0/2 := by linarith [htgap,hHIbottom]
      have htop : t+Hj/2≤T := by linarith [httop,hheight]
      intro z hz
      rcases hz with ⟨hzx,hzt⟩
      have hzx' : PParabolic.spatialLength (z.1-x)<8*(σI^j*RI) := by
        simpa only [PParabolic.Regularity.LocalEnergy.Hot.spatialBall,Set.mem_ofPred_eq] using hzx
      have htri : PParabolic.spatialLength z.1≤PParabolic.spatialLength (z.1-x)+PParabolic.spatialLength x := by
        simpa only [sub_zero] using dcB_spatialLength_sub_triangle z.1 x 0
      have hspace : z.1∈D := by
        change PParabolic.spatialLength z.1<R0
        calc
          PParabolic.spatialLength z.1≤PParabolic.spatialLength (z.1-x)+PParabolic.spatialLength x := htri
          _<8*(σI^j*RI)+PParabolic.spatialLength x := by linarith
          _≤τrad/2+PParabolic.spatialLength x := by linarith
          _<R0 := by linarith [hxgap]
      have hztlower : b<z.2 := by
        have hcenterlower : t-HI0/2≤t-Hj/2 := by linarith [hheight]
        exact (lt_of_lt_of_le hbottom hcenterlower).trans hzt.1
      have hztupper : z.2<T := lt_of_lt_of_le hzt.2 htop
      change z.1∈D∧z.2∈Ioo b T
      exact ⟨hspace,⟨hztlower,hztupper⟩⟩
    have hterminalPointwise (x : PParabolic.Space n) (hxgap : τrad≤R0-PParabolic.spatialLength x)
        (lo hi : ℕ→ℝ)
        (hbounds : ∀ j, ∀ᵐ z ∂volume.restrict
          (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x (8*(σT^j*RT))×ˢ
            Ioo (T-KT*(θT^j*ωT)^(2-p.val)*(σT^j*RT)^p.val) T),
          lo j≤u z∧u z≤hi j) (j : ℕ) :
        ∀ z (hz : z∈PParabolic.Regularity.LocalEnergy.Hot.spatialBall x (8*(σT^j*RT))×ˢ
          Ioo (T-KT*(θT^j*ωT)^(2-p.val)*(σT^j*RT)^p.val) T),
          lo j≤subtypeRawValue U vU z∧subtypeRawValue U vU z≤hi j := by
      let Q : Set (PParabolic.Space n×ℝ) := PParabolic.Regularity.LocalEnergy.Hot.spatialBall x (8*(σT^j*RT))×ˢ
        Ioo (T-KT*(θT^j*ωT)^(2-p.val)*(σT^j*RT)^p.val) T
      have hQopen : IsOpen Q := by
        simpa [Q] using (PParabolic.Regularity.Internal.LocalEnergy.Hot.isOpen_spatialBall x (8*(σT^j*RT))).prod isOpen_Ioo
      have hQsub : Q⊆U := by simpa [Q] using hterminalScope x hxgap j
      exact pointwise_interval_from_ae (U:=U) (Q:=Q) hQopen hQsub
        vU hvU u hvRawAE (lo j) (hi j) (hbounds j)
    have hcenterPointwise (x : PParabolic.Space n) (t : ℝ)
        (hxgap : τrad≤R0-PParabolic.spatialLength x)
        (htgap : τtime≤t-b) (httop : HI0/2≤T-t)
        (lo hi : ℕ→ℝ)
        (hbounds : ∀ j, ∀ᵐ z ∂volume.restrict
          (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x (8*(σI^j*RI))×ˢ
            Ioo (t-KI*(θI^j*ωI)^(2-p.val)*(σI^j*RI)^p.val/2)
                (t+KI*(θI^j*ωI)^(2-p.val)*(σI^j*RI)^p.val/2)),
          lo j≤u z∧u z≤hi j) (j : ℕ) :
        ∀ z (hz : z∈PParabolic.Regularity.LocalEnergy.Hot.spatialBall x (8*(σI^j*RI))×ˢ
          Ioo (t-KI*(θI^j*ωI)^(2-p.val)*(σI^j*RI)^p.val/2)
              (t+KI*(θI^j*ωI)^(2-p.val)*(σI^j*RI)^p.val/2)),
          lo j≤subtypeRawValue U vU z∧subtypeRawValue U vU z≤hi j := by
      let Q : Set (PParabolic.Space n×ℝ) := PParabolic.Regularity.LocalEnergy.Hot.spatialBall x (8*(σI^j*RI))×ˢ
        Ioo (t-KI*(θI^j*ωI)^(2-p.val)*(σI^j*RI)^p.val/2)
            (t+KI*(θI^j*ωI)^(2-p.val)*(σI^j*RI)^p.val/2)
      have hQopen : IsOpen Q := by
        simpa [Q] using (PParabolic.Regularity.Internal.LocalEnergy.Hot.isOpen_spatialBall x (8*(σI^j*RI))).prod isOpen_Ioo
      have hQsub : Q⊆U := by
        simpa [Q] using hcenterScope x t hxgap htgap httop j
      exact pointwise_interval_from_ae (U:=U) (Q:=Q) hQopen hQsub
        vU hvU u hvRawAE (lo j) (hi j) (hbounds j)
    have hterminalClosedBound (x : PParabolic.Space n) (hxgap : τrad≤R0-PParabolic.spatialLength x)
        (lo hi : ℕ→ℝ)
        (hbounds : ∀ j, ∀ᵐ z ∂volume.restrict
          (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x (8*(σT^j*RT))×ˢ
            Ioo (T-KT*(θT^j*ωT)^(2-p.val)*(σT^j*RT)^p.val) T),
          lo j≤u z∧u z≤hi j) (j : ℕ)
        (w : C) (hwspace : w.1.1∈PParabolic.Regularity.LocalEnergy.Hot.spatialBall x (8*(σT^j*RT)))
        (hwtime : T-KT*(θT^j*ωT)^(2-p.val)*(σT^j*RT)^p.val<w.1.2)
        (hwtop : w.1.2≤T) : lo j≤V w∧V w≤hi j := by
      let Hj : ℝ := KT*(θT^j*ωT)^(2-p.val)*(σT^j*RT)^p.val
      by_cases hwt : w.1.2<T
      · have hQ : w.1∈PParabolic.Regularity.LocalEnergy.Hot.spatialBall x (8*(σT^j*RT))×ˢIoo (T-Hj) T := by
          exact ⟨hwspace,⟨by simpa [Hj] using hwtime,hwt⟩⟩
        have hpt := hterminalPointwise x hxgap lo hi hbounds j w.1 hQ
        have hwU : w.1∈U := hterminalScope x hxgap j hQ
        have hraw := hrawValue w hwU
        rw [hraw] at hpt
        exact hpt
      · have hwtEq : w.1.2=T := le_antisymm hwtop (le_of_not_gt hwt)
        let A : Set C := {z | z.1∈PParabolic.Regularity.LocalEnergy.Hot.spatialBall x (8*(σT^j*RT))×ˢIoo (T-Hj) T}
        have hA : ∀ z∈A, lo j≤V z∧V z≤hi j := by
          intro z hz
          have hzQ : z.1∈PParabolic.Regularity.LocalEnergy.Hot.spatialBall x (8*(σT^j*RT))×ˢIoo (T-Hj) T := hz
          have hpt := hterminalPointwise x hxgap lo hi hbounds j z.1 hzQ
          have hzU : z.1∈U := hterminalScope x hxgap j hzQ
          have hraw := hrawValue z hzU
          rw [hraw] at hpt
          exact hpt
        have hspace : w.1.1∈PParabolic.Regularity.LocalEnergy.Hot.spatialBall x (8*(σT^j*RT)) := hwspace
        have hbottom : b<T-Hj := by
          have hbase : b<T-HT0 := hbottomTglobal
          have hheight : Hj≤HT0 := by simpa [Hj] using hHTall j
          linarith
        let wtop : C := ⟨(w.1.1,T),⟨w.2.1,⟨le_of_lt hbt,le_rfl⟩⟩⟩
        have hwtopEq : wtop=w := by
          apply Subtype.ext
          exact Prod.ext rfl hwtEq.symm
        have hclosure : wtop∈closure A := by
          simpa [A,Hj] using terminal_packet_center_mem_closure D x w.1.1 b T
            (8*(σT^j*RT)) Hj w.2.1 hspace hbottom
              (by
                dsimp [Hj]
                exact mul_pos (mul_pos (by linarith [hKT])
                  (Real.rpow_pos_of_pos (mul_pos (pow_pos hθT.1 j) hωT) _))
                  (Real.rpow_pos_of_pos (mul_pos (pow_pos hσT j) hRT) _))
        have hlim := interval_bound_on_closure V hV A (lo j) (hi j) hA hclosure
        simpa [hwtopEq] using hlim
    have hcenterPacket : ∀ (x : PParabolic.Space n) (t : ℝ),
        τrad≤R0-PParabolic.spatialLength x → τtime≤t-b → HI0/2≤T-t →
        ∃ lo hi : ℕ→ℝ,
          (∀ j, hi j-lo j=θI^j*ωI) ∧
          ∀ j (q : closedDegenerateCylinder n R0 b T),
            q.1∈PParabolic.Regularity.LocalEnergy.Hot.spatialBall x (8*(σI^j*RI))×ˢ
              Ioo (t-KI*(θI^j*ωI)^(2-p.val)*(σI^j*RI)^p.val/2)
                  (t+KI*(θI^j*ωI)^(2-p.val)*(σI^j*RI)^p.val/2) →
            lo j≤V q ∧ V q≤hi j := by
      intro x t hxgap htgap httop
      obtain ⟨lo,hi,c,hwidth,hbounds,hcmem⟩ := hcenterAt x t hxgap htgap httop
      refine ⟨lo,hi,hwidth,?_⟩
      intro j q hq
      have hpoint := hcenterPointwise x t hxgap htgap httop lo hi hbounds j q.1 hq
      have hqu : q.1∈U := hcenterScope x t hxgap htgap httop j hq
      rw [hrawValue q hqu] at hpoint
      exact hpoint
    have hterminalPacket : ∀ (x : PParabolic.Space n), τrad≤R0-PParabolic.spatialLength x →
        ∃ lo hi : ℕ→ℝ,
          (∀ j, hi j-lo j=θT^j*ωT) ∧
          ∀ j (q : closedDegenerateCylinder n R0 b T),
            q.1.1∈PParabolic.Regularity.LocalEnergy.Hot.spatialBall x (8*(σT^j*RT)) →
            T-KT*(θT^j*ωT)^(2-p.val)*(σT^j*RT)^p.val<q.1.2 →
            q.1.2≤T → lo j≤V q ∧ V q≤hi j := by
      intro x hxgap
      obtain ⟨lo,hi,c,hwidth,hbounds,hcmem⟩ := hterminalAt x hxgap
      refine ⟨lo,hi,hwidth,?_⟩
      intro j q hspace hbottom htop
      exact hterminalClosedBound x hxgap lo hi hbounds j q hspace hbottom htop
    refine ⟨V,hV,hVbound,hVzero,hVdecay,hVae,?_⟩
    clear hVae hEvolution hzero hRep
    clear hcore hstepT hscaleI hscaleT hforceScaleI hforceScaleT
    have hδbspace' : δ≤δbspace := by
      dsimp [δ]
      exact (min_le_left _ _).trans (min_le_left _ _)
    have hδbtime' : δ≤δbtime := by
      dsimp [δ]
      exact (min_le_left _ _).trans (min_le_right _ _)
    have hδi' : δ≤δi := by dsimp [δ]; exact min_le_right _ _ |>.trans (min_le_left _ _)
    have hδt' : δ≤δt := by dsimp [δ]; exact min_le_right _ _ |>.trans (min_le_right _ _)
    have hδispace' : δi≤δispace := by
      dsimp [δi]
      exact (min_le_left _ _).trans (min_le_left _ _)
    have hδitime' : δi≤δitime := by
      dsimp [δi]
      exact (min_le_left _ _).trans (min_le_right _ _)
    have hδHI0' : δi≤HI0/4 := by dsimp [δi]; exact min_le_right _ _
    have hδtspace' : δt≤δtspace := by dsimp [δt]; exact min_le_left _ _
    have hδttime' : δt≤δttime := by dsimp [δt]; exact min_le_right _ _
    have hDclosureC : ∀ q : closedDegenerateCylinder n R0 b T,
        PParabolic.spatialLength q.1.1≤R0 := by
      intro q
      exact hDclosure q.2.1
    have hCnormEq : Cnorm=‖PParabolic.HilbertVec.ofVecL n‖ := rfl
    exact dcB_uniform_pairwise_from_packets p R0 b T F Fplus ε δrad τrad τtime δ
      hε hF hFplusEq hδrad rfl hτtime rfl
      Cnorm δbspace δbtime δispace δitime δtspace δttime δi δt HI0 HIj HTj
      jI jT KI θI σI RI KT θT σT RT ωI ωT hCnorm hδ hCnormEq
      rfl le_rfl rfl rfl rfl rfl
      hδbspace' hδbtime' hδi' hδt' hδispace' hδitime' hδHI0' hδtspace' hδttime'
      hσI.1 (by linarith [hσI.2]) hRI hσT hRT rfl rfl hHIj hHTj hHIterm
      hwidthI hwidthT V hVbound hDclosureC hRad hcenterPacket hterminalPacket
  ·
    refine ⟨1,by norm_num,?_⟩
    intro b T hTL hbt
    have hL' : 0<L := by rw [← hTL]; linarith
    exact (False.elim ((not_lt_of_ge (le_of_not_gt hL)) hL'))

/-- In dimension at least two and for p > 2, obtain a closed-cylinder uniform continuity modulus for
bounded energy solutions with essentially bounded, almost-everywhere strongly measurable forcing
and the prescribed zero traces. -/
theorem _root_.PParabolic.IsWeakForcedSolution.Internal.continuous_closure_uniform_modulus
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (R0 L F M : ℝ) (hR0 : 0 < R0) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ b T : ℝ, (hTL : T-b=L) → (hbt : b<T) →
    ∀ (u f : PParabolic.Space n×ℝ→ℝ) (G : PParabolic.Space n×ℝ→PParabolic.HilbertVec n),
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall R0) b T u G →
      AEStronglyMeasurable f (volume.restrict (PParabolic.euclideanBall R0×ˢIoo b T)) →
      (∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall R0×ˢIoo b T), |f z|≤F) →
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.euclideanBall R0×ˢIoo b T),
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val)
          (volume.restrict (PParabolic.euclideanBall R0×ˢIoo b T)) ∧
        Integrable (fun z=>f z*φ.val z)
          (volume.restrict (PParabolic.euclideanBall R0×ˢIoo b T)) ∧
        (∫ z,PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z ∂volume.restrict
            (PParabolic.euclideanBall R0×ˢIoo b T))=
          ∫ z,f z*φ.val z ∂volume.restrict (PParabolic.euclideanBall R0×ˢIoo b T)) →
      (∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall R0×ˢIoo b T), |u z|≤M) →
      (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R0) b T) →
      (a : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall R0)
        (PParabolic.Analysis.isBounded_euclideanBall R0)) →
      (du : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall R0)
        (PParabolic.Analysis.isBounded_euclideanBall R0)) →
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p (PParabolic.Analysis.isOpen_euclideanBall R0)
        (PParabolic.Analysis.isBounded_euclideanBall R0) (PParabolic.Elliptic.LocalEnergy.Degenerate.two_lt_implies_energy_embedding hp)
        (fun x t _=>f (x,t.val)) P a du →
      P (PParabolic.FunctionSpaces.Evolution.initialTime hbt)=0 →
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x=>u (x,t.val))=ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R0)]
          (P.interior t : PParabolic.Space n→ℝ)) →
      ∃ V : (closure (PParabolic.euclideanBall (n:=n) R0)×ˢIcc b T)→ℝ,
        Continuous V ∧
        (∀ q, |V q|≤min (PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion p R0 F q.1.1) (F*(q.1.2-b))) ∧
        (∀ q, q.1.1∉PParabolic.euclideanBall R0 ∨ q.1.2=b→V q=0) ∧
        (∀ ε' : ℝ, 0<ε'→∃ δx δt : ℝ, 0<δx∧0<δt∧
          ∀ q : closure (PParabolic.euclideanBall (n:=n) R0)×ˢIcc b T,
            ((∃ y,y∈frontier (PParabolic.euclideanBall (n:=n) R0)∧dist q.1.1 y<δx)∨
              q.1.2-b<δt)→
              |min (PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion p R0 F q.1.1) (F*(q.1.2-b))|<ε') ∧
        (∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall R0×ˢIoo b T),
          ∀ hz : z∈PParabolic.euclideanBall R0×ˢIoo b T,
            V ⟨z,⟨subset_closure hz.1,⟨hz.2.1.le,hz.2.2.le⟩⟩⟩=u z) ∧
        ∀ q q' : closure (PParabolic.euclideanBall (n:=n) R0)×ˢIcc b T,
          dist q q'<δ→|V q-V q'|<ε :=
  @exists_degenerate_full_closed_cylinder_uniform_modulus n hn p hp R0 L F M hR0

end Wiener.LocalEnergy.Degenerate

