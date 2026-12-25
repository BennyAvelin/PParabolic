/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ForcedCenteredIteration
public import PParabolic.Regularity.Degenerate.InteriorContinuity
public import PParabolic.Regularity.Entropy.Estimate.ContinuousRepresentative
public import PParabolic.Equation.Weak.Trace.SpatialCoherence
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.SmoothLiftingSolution

import Mathlib.Tactic
import PParabolic.FunctionSpaces.TimeDependent.TimeMeasureLemmas
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak

/-! Fixed-top forced oscillation intervals from original local energy data. -/
public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal

namespace Wiener.LocalEnergy.Weak

/-- The fixed-top exhaustion theorem iterates on nested cylinders whose top
is the same real time at every stage. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_degenerate_terminal_interval_packet_of_fixed_top_step
    {n : ℕ} {p : PParabolic.Exponent} (_hp : 2 < p.val)
    (K cf θ ε σ : ℝ)
    (hK : 1 < K) (hcf : 0 < cf) (hθ : θ ∈ Ioo 0 1)
    (_hε : ε ∈ Ioo 0 1) (hθeq : θ = 1-ε/2)
    (hσ : 0 < σ) (h8σ : 8*σ < 1)
    (hscale : K*θ^(2-p.val)*σ^p.val ≤ 1)
    (hforceScale : σ^p.val ≤ θ^(p.val-1))
    (hstep : ∀ (x0 : PParabolic.Space n) (R ω s m M F : ℝ),
      0 < R → 0 < ω → M-m=ω → 0 ≤ F →
      let H := K*ω^(2-p.val)*R^p.val
      let B := {x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < 8*R}
      let Q := B ×ˢ Ioo s (s+H)
      ∀ (u f : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p B s (s+H) u G →
        AEStronglyMeasurable f (volume.restrict Q) →
        (∀ᵐ z ∂volume.restrict Q, |f z| ≤ F) →
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val) (volume.restrict Q) ∧
          Integrable (fun z => f z*φ.val z) (volume.restrict Q) ∧
          (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z ∂volume.restrict Q) =
            ∫ z, f z*φ.val z ∂volume.restrict Q) →
        (∀ᵐ z ∂volume.restrict Q, m ≤ u z ∧ u z ≤ M) →
        F*R^p.val ≤ cf*ω^(p.val-1) →
        ∃ t r : ℕ → ℝ,
          StrictAnti t ∧ Monotone r ∧ Tendsto t atTop (𝓝 s) ∧
          Tendsto r atTop (𝓝 R) ∧
          (∀ j, t j ∈ Ioo s (s+H) ∧ 0 < r j ∧ r j ≤ R ∧
            (r j)^p.val=R^p.val-(t j-s)/(K*ω^(2-p.val)) ∧
            t j+K*ω^(2-p.val)*(r j)^p.val=s+H ∧
            F*(r j)^p.val ≤ cf*ω^(p.val-1) ∧
            ∀ ρ : ℝ, 0 < ρ → ρ < 8*r j →
              MemLp (fun x => u (x,t j)) 2
                (volume.restrict {x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < ρ}) ∧
              Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
                ∫⁻ a in Ioo (t j) (t j+h), eLpNorm (fun x => u (x,a)-u (x,t j)) 2
                  (volume.restrict {x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < ρ}))
                (𝓝[>] 0) (𝓝 0)) ∧
          (((∀ j, ∀ᵐ z ∂volume.restrict
              ({x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < 2*r j} ×ˢ
                Ioo (s+H-ω^(2-p.val)*(r j)^p.val) (s+H)),
                m+ε*ω/2 ≤ u z ∧ u z ≤ M) ∧
            (∀ᵐ z ∂volume.restrict
              ({x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < 2*R} ×ˢ
                Ioo (s+H-ω^(2-p.val)*R^p.val) (s+H)),
                m+ε*ω/2 ≤ u z ∧ u z ≤ M)) ∨
           ((∀ j, ∀ᵐ z ∂volume.restrict
              ({x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < 2*r j} ×ˢ
                Ioo (s+H-ω^(2-p.val)*(r j)^p.val) (s+H)),
                m ≤ u z ∧ u z ≤ M-ε*ω/2) ∧
            (∀ᵐ z ∂volume.restrict
              ({x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < 2*R} ×ˢ
                Ioo (s+H-ω^(2-p.val)*R^p.val) (s+H)),
                m ≤ u z ∧ u z ≤ M-ε*ω/2))))
    (x0 : PParabolic.Space n) (R ω0 F M T : ℝ)
    (hR : 0 < R) (hω : 0 < ω0) (hF : 0 ≤ F) (_hM : 0 ≤ M)
    (hamp : 2*M ≤ ω0)
    (hsmall : F*R^p.val ≤ cf*ω0^(p.val-1))
    (u f : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hEnergy : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R))
      (T-K*ω0^(2-p.val)*R^p.val) T u G)
    (hfmeas : AEStronglyMeasurable f
      (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ
        Ioo (T-K*ω0^(2-p.val)*R^p.val) T)))
    (hfBound : ∀ᵐ z ∂volume.restrict
      (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo (T-K*ω0^(2-p.val)*R^p.val) T), |f z| ≤ F)
    (heq : ∀ φ : PParabolic.Analysis.smoothTestSubmodule
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo (T-K*ω0^(2-p.val)*R^p.val) T),
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val)
          (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ
            Ioo (T-K*ω0^(2-p.val)*R^p.val) T)) ∧
      Integrable (fun z => f z*φ.val z)
          (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ
            Ioo (T-K*ω0^(2-p.val)*R^p.val) T)) ∧
      (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z ∂volume.restrict
          (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo (T-K*ω0^(2-p.val)*R^p.val) T)) =
        ∫ z, f z*φ.val z ∂volume.restrict
          (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo (T-K*ω0^(2-p.val)*R^p.val) T))
    (huBound : ∀ᵐ z ∂volume.restrict
      (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo (T-K*ω0^(2-p.val)*R^p.val) T), |u z| ≤ M) :
    ∃ lo hi : ℕ → ℝ, ∃ c : ℝ,
      (∀ j, hi j-lo j=θ^j*ω0) ∧
      (∀ j, ∀ᵐ z ∂volume.restrict
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*(σ^j*R)) ×ˢ
          Ioo (T-K*(θ^j*ω0)^(2-p.val)*(σ^j*R)^p.val) T),
        lo j ≤ u z ∧ u z ≤ hi j) ∧
      (∀ j k, ∃ a : ℝ, lo j ≤ a ∧ a ≤ hi j ∧ lo k ≤ a ∧ a ≤ hi k) ∧
      CauchySeq (fun j => (lo j+hi j)/2) ∧
      Tendsto (fun j => (lo j+hi j)/2) atTop (𝓝 c) ∧
      (∀ j, lo j ≤ c ∧ c ≤ hi j) := by
  let Rj : ℕ → ℝ := fun j => σ^j*R
  let ωj : ℕ → ℝ := fun j => θ^j*ω0
  let Hj : ℕ → ℝ := fun j => K*(ωj j)^(2-p.val)*(Rj j)^p.val
  let Q : ℕ → Set (PParabolic.Space n × ℝ) := fun j =>
    PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*Rj j) ×ˢ Ioo (T-Hj j) T
  let ρ : ℝ := θ^(2-p.val)*σ^p.val
  have hKpos : 0 < K := by linarith
  have hθpos : 0 < θ := hθ.1
  have hθlt : θ < 1 := hθ.2
  have hσlt : σ < 1 := by nlinarith [h8σ]
  have hρpos : 0 < ρ := by dsimp [ρ]; positivity
  have hKρ : K*ρ ≤ 1 := by simpa only [ρ,mul_assoc] using hscale
  have hρlt : ρ < 1 := by
    by_contra hnot
    have hρone : 1 ≤ ρ := le_of_not_gt hnot
    have hmul := mul_le_mul_of_nonneg_left hρone hKpos.le
    dsimp [ρ] at hmul
    nlinarith [hscale]
  have hRpos (j : ℕ) : 0 < Rj j := by
    dsimp [Rj]
    exact mul_pos (pow_pos hσ j) hR
  have hωpos (j : ℕ) : 0 < ωj j := by
    dsimp [ωj]
    exact mul_pos (pow_pos hθpos j) hω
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
    rw [Real.mul_rpow hθpos.le (hωpos j).le,
      Real.mul_rpow hσ.le (hRpos j).le]
    dsimp [ρ]
    ring
  have hH0pos : 0 < Hj 0 := by dsimp [Hj,Rj,ωj]; positivity
  have hHgeom (j : ℕ) : Hj j=Hj 0*ρ^j := by
    induction j with
    | zero => simp
    | succ j ih => rw [hHrec,ih,pow_succ]; ring
  have hHle (j : ℕ) : Hj j ≤ Hj 0 := by
    rw [hHgeom]
    exact mul_le_of_le_one_right hH0pos.le (pow_le_one₀ hρpos.le hρlt.le)
  have hHpos (j : ℕ) : 0 < Hj j := by dsimp [Hj]; positivity
  have hH0eq : Hj 0=K*ω0^(2-p.val)*R^p.val := by simp [Hj,Rj,ωj]
  have hR0eq : Rj 0=R := by simp [Rj]
  have hRle (j : ℕ) : Rj j ≤ R := by
    dsimp [Rj]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (show σ^j ≤ 1 from pow_le_one₀ hσ.le hσlt.le) hR.le
  have hforces (j : ℕ) : F*(Rj j)^p.val ≤ cf*(ωj j)^(p.val-1) := by
    induction j with
    | zero => simpa [Rj,ωj] using hsmall
    | succ j ih =>
      calc
        F*(Rj (j+1))^p.val = (F*(Rj j)^p.val)*σ^p.val := by
          rw [hRrec]
          rw [Real.mul_rpow hσ.le (hRpos j).le]
          ring
        _ ≤ (cf*(ωj j)^(p.val-1))*σ^p.val :=
          mul_le_mul_of_nonneg_right ih (Real.rpow_nonneg hσ.le p.val)
        _ ≤ (cf*(ωj j)^(p.val-1))*θ^(p.val-1) :=
          mul_le_mul_of_nonneg_left hforceScale (by positivity)
        _ = cf*(ωj (j+1))^(p.val-1) := by
          rw [hωrec,Real.mul_rpow hθpos.le (hωpos j).le]
          ring
  have hDle (j : ℕ) : PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*Rj j) ⊆ PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) := by
    apply PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_mono
    exact mul_le_mul_of_nonneg_left (hRle j) (by norm_num)
  have hQsubset (j : ℕ) : Q j ⊆ Q 0 := by
    intro z hz
    refine ⟨?_,⟨?_,hz.2.2⟩⟩
    · simpa only [Q,Rj,hR0eq] using hDle j hz.1
    have hbottom : T-Hj 0 ≤ T-Hj j := by linarith [hHle j]
    exact lt_of_le_of_lt hbottom hz.2.1
  have hQ0 : Q 0 = PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ
      Ioo (T-K*ω0^(2-p.val)*R^p.val) T := by
    ext z
    simp only [Q,Set.mem_prod,Set.mem_Ioo]
    rw [hR0eq,hH0eq]
  have hfinite : ∀ j : ℕ, ∃ m M : ℝ, M-m=ωj j ∧
      ∀ᵐ z ∂volume.restrict (Q j),m≤u z∧u z≤M := by
    intro j
    induction j with
    | zero =>
      refine ⟨-ω0/2,ω0/2,by ring,?_⟩
      have hbound : ∀ᵐ z ∂volume.restrict (Q 0), |u z|≤M := by
        rw [hQ0]
        exact huBound
      filter_upwards [hbound] with z hz
      have habs := abs_le.mp hz
      constructor <;> linarith [habs.1,habs.2,hamp]
    | succ j ih =>
      obtain ⟨m,M,hgap,hbound⟩ := ih
      let s : ℝ := T-Hj j
      have hsH : s+Hj j=T := by dsimp [s]; ring
      have htimeJ : Ioo s T ⊆ Ioo (T-Hj 0) T := by
        intro t ht
        have hbottom : T-Hj 0 ≤ s := by dsimp [s]; linarith [hHle j]
        exact ⟨lt_of_le_of_lt hbottom ht.1,ht.2⟩
      have htimeJ0 : Ioo s T ⊆
          Ioo (T-K*ω0^(2-p.val)*R^p.val) T := by
        simpa only [hH0eq] using htimeJ
      have hEnergyJ : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*Rj j)) s T u G :=
        (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict (h := hEnergy) (by simpa only [Rj,hR0eq] using hDle j) htimeJ0)
      have hEnergyStep : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*Rj j)) s (s+Hj j) u G := by
        simpa only [hsH] using hEnergyJ
      have hQeq : Q j = PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*Rj j) ×ˢ Ioo s (s+Hj j) := by
        ext z
        simp only [Q,Set.mem_prod,Set.mem_Ioo]
        constructor
        · rintro ⟨hx,htl,htr⟩
          exact ⟨hx,by simpa [s] using htl,by rw [hsH]; exact htr⟩
        · rintro ⟨hx,htl,htr⟩
          exact ⟨hx,by simpa [s] using htl,by rw [← hsH]; exact htr⟩
      have hboundJ : ∀ᵐ z ∂volume.restrict
          (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*Rj j) ×ˢ Ioo s (s+Hj j)),m≤u z∧u z≤M := by
        simpa only [hQeq] using hbound
      have hQsubU : PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*Rj j) ×ˢ Ioo s (s+Hj j) ⊆ Q 0 := by
        rw [← hQeq]
        exact hQsubset j
      have hQsubInitial : PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*Rj j) ×ˢ Ioo s (s+Hj j) ⊆
          PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ
            Ioo (T-K*ω0^(2-p.val)*R^p.val) T := by
        simpa only [hQ0] using hQsubU
      have hfmeasJ : AEStronglyMeasurable f (volume.restrict
          (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*Rj j) ×ˢ Ioo s (s+Hj j))) :=
        hfmeas.mono_measure (Measure.restrict_mono hQsubInitial le_rfl)
      have hfBoundJ : ∀ᵐ z ∂volume.restrict
          (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*Rj j) ×ˢ Ioo s (s+Hj j)),|f z|≤F :=
        ae_mono (Measure.restrict_mono hQsubInitial le_rfl) hfBound
      have heqJ := PParabolic.Regularity.Internal.LocalEnergy.Weak.forced_equation_restrict_tests hQsubInitial heq
      have hstepJ := hstep x0 (Rj j) (ωj j) s m M F
        (hRpos j) (hωpos j) hgap hF u f G hEnergyStep hfmeasJ hfBoundJ heqJ hboundJ
        (hforces j)
      obtain ⟨t,r,_hanti,_hrmono,_htlim,_hrlim,_hdata,hAlt⟩ := hstepJ
      have hHnext : Hj (j+1) ≤ (ωj j)^(2-p.val)*(Rj j)^p.val := by
        rw [hHrec j]
        have hfactor : Hj j*ρ = (K*ρ)*((ωj j)^(2-p.val)*(Rj j)^p.val) := by
          dsimp [Hj,ρ]
          ring
        rw [hfactor]
        have hmul := mul_le_mul_of_nonneg_right hKρ
          (by positivity : 0 ≤ (ωj j)^(2-p.val)*(Rj j)^p.val)
        simpa only [one_mul] using hmul
      have hRnext : 8*Rj (j+1) ≤ 2*Rj j := by
        rw [hRrec]
        nlinarith [h8σ,hRpos j]
      rcases hAlt with hlow | hhigh
      · let m' := m+ε*(ωj j)/2
        let M' := M
        have hgap' : M'-m'=θ*ωj j := by
          dsimp [m',M']
          rw [hθeq]
          rw [← hgap]
          ring
        have hreceiver : ∀ᵐ z ∂volume.restrict
            ({x : PParabolic.Space n | PParabolic.spatialLength (x-x0)<2*Rj j} ×ˢ
              Ioo (s+Hj j-(ωj j)^(2-p.val)*(Rj j)^p.val) (s+Hj j)),
            m'≤u z∧u z≤M' := by
          have hh := hlow.2
          simpa [m',M',Hj] using hh
        have hnextSub : Q (j+1) ⊆
            ({x : PParabolic.Space n | PParabolic.spatialLength (x-x0)<2*Rj j} ×ˢ
              Ioo (s+Hj j-(ωj j)^(2-p.val)*(Rj j)^p.val) (s+Hj j)) := by
          intro z hz
          change z.1∈PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*Rj (j+1)) ∧
            z.2∈Ioo (T-Hj (j+1)) T at hz
          have hbottom : T-Hj (j+1) ≥
              s+Hj j-(ωj j)^(2-p.val)*(Rj j)^p.val := by
            rw [hsH]
            linarith [hHnext]
          have htop : z.2 < s+Hj j := by rw [hsH]; exact hz.2.2
          exact ⟨PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_mono x0 hRnext hz.1,
            ⟨lt_of_le_of_lt hbottom hz.2.1,htop⟩⟩
        have hnextBound : ∀ᵐ z ∂volume.restrict (Q (j+1)),m'≤u z∧u z≤M' :=
          ae_mono (Measure.restrict_mono hnextSub le_rfl) hreceiver
        have hgapNext : M'-m'=ωj (j+1) := by rw [hωrec]; exact hgap'
        exact ⟨m',M',hgapNext,hnextBound⟩
      · let m' := m
        let M' := M-ε*(ωj j)/2
        have hgap' : M'-m'=θ*ωj j := by
          dsimp [m',M']
          rw [hθeq]
          rw [← hgap]
          ring
        have hreceiver : ∀ᵐ z ∂volume.restrict
            ({x : PParabolic.Space n | PParabolic.spatialLength (x-x0)<2*Rj j} ×ˢ
              Ioo (s+Hj j-(ωj j)^(2-p.val)*(Rj j)^p.val) (s+Hj j)),
            m'≤u z∧u z≤M' := by
          have hh := hhigh.2
          simpa [m',M',Hj] using hh
        have hnextSub : Q (j+1) ⊆
            ({x : PParabolic.Space n | PParabolic.spatialLength (x-x0)<2*Rj j} ×ˢ
              Ioo (s+Hj j-(ωj j)^(2-p.val)*(Rj j)^p.val) (s+Hj j)) := by
          intro z hz
          change z.1∈PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*Rj (j+1)) ∧
            z.2∈Ioo (T-Hj (j+1)) T at hz
          have hbottom : T-Hj (j+1) ≥
              s+Hj j-(ωj j)^(2-p.val)*(Rj j)^p.val := by
            rw [hsH]
            linarith [hHnext]
          have htop : z.2 < s+Hj j := by rw [hsH]; exact hz.2.2
          exact ⟨PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_mono x0 hRnext hz.1,
            ⟨lt_of_le_of_lt hbottom hz.2.1,htop⟩⟩
        have hnextBound : ∀ᵐ z ∂volume.restrict (Q (j+1)),m'≤u z∧u z≤M' :=
          ae_mono (Measure.restrict_mono hnextSub le_rfl) hreceiver
        have hgapNext : M'-m'=ωj (j+1) := by rw [hωrec]; exact hgap'
        exact ⟨m',M',hgapNext,hnextBound⟩
  choose lo hi hgap hbound using hfinite
  have hgapExplicit (j : ℕ) : hi j-lo j=θ^j*ω0 := by simpa [ωj] using hgap j
  have hboundQ (j : ℕ) : ∀ᵐ z ∂volume.restrict (Q j),lo j≤u z∧u z≤hi j := hbound j
  let midpoint : ℕ → ℝ := fun j => (lo j+hi j)/2
  have hQopen (j : ℕ) : IsOpen (Q j) :=
    (PParabolic.Regularity.Internal.LocalEnergy.Hot.isOpen_spatialBall x0 (8*Rj j)).prod (by simpa [Q] using isOpen_Ioo)
  have hQcenter (j : ℕ) : (x0,T-Hj j/2) ∈ Q j := by
    refine ⟨?_,?_⟩
    · change PParabolic.spatialLength (x0-x0)<8*Rj j
      simp [PParabolic.Analysis.spatialLength_eq_norm]
      positivity
    · constructor <;> linarith [hHpos j]
  have hQpair (j k : ℕ) : ∃ a : ℝ,lo j≤a∧a≤hi j∧lo k≤a∧a≤hi k := by
    let O := Q j ∩ Q k
    have hOopen : IsOpen O := (hQopen j).inter (hQopen k)
    have hminpos : 0<min (Hj j) (Hj k) := lt_min (hHpos j) (hHpos k)
    have hOne : volume O≠0 := hOopen.measure_ne_zero volume ⟨(x0,T-(min (Hj j) (Hj k))/2),?_⟩
    · have hbj : ∀ᵐ z ∂volume.restrict O,lo j≤u z∧u z≤hi j :=
        ae_mono (Measure.restrict_mono Set.inter_subset_left le_rfl) (hboundQ j)
      have hbk : ∀ᵐ z ∂volume.restrict O,lo k≤u z∧u z≤hi k :=
        ae_mono (Measure.restrict_mono Set.inter_subset_right le_rfl) (hboundQ k)
      obtain ⟨z,_hzO,hz⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hOne (hbj.and hbk)
      exact ⟨u z,hz.1.1,hz.1.2,hz.2.1,hz.2.2⟩
    · constructor
      · constructor
        · change PParabolic.spatialLength (x0-x0)<8*Rj j
          simp [PParabolic.Analysis.spatialLength_eq_norm]
          positivity
        · have hmin : min (Hj j) (Hj k) ≤ Hj j := min_le_left _ _
          constructor <;> linarith [hHpos j,hminpos]
      · constructor
        · change PParabolic.spatialLength (x0-x0)<8*Rj k
          simp [PParabolic.Analysis.spatialLength_eq_norm]
          positivity
        · have hmin : min (Hj j) (Hj k) ≤ Hj k := min_le_right _ _
          constructor <;> linarith [hHpos k,hminpos]
  have hθpow : Tendsto (fun j : ℕ => θ^j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hθpos.le hθlt
  have hwidthlim : Tendsto (fun j : ℕ => θ^j*ω0) atTop (𝓝 0) := by
    simpa [mul_comm] using (tendsto_const_nhds.mul hθpow)
  have hmidCauchy : CauchySeq midpoint := by
    rw [Metric.cauchySeq_iff]
    intro δ hδ
    have hnear : ∀ᶠ j : ℕ in atTop, dist (θ^j*ω0) 0<δ :=
      (Metric.tendsto_nhds.1 hwidthlim) δ hδ
    obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 hnear
    refine ⟨N,?_⟩
    intro j hj k hk
    have hjw : θ^j*ω0<δ := by
      have hh := hN j hj
      rw [Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg (pow_nonneg hθpos.le j) hω.le)] at hh
      exact hh
    have hkw : θ^k*ω0<δ := by
      have hh := hN k hk
      rw [Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg (pow_nonneg hθpos.le k) hω.le)] at hh
      exact hh
    have hdist : dist (midpoint j) (midpoint k) ≤ ((θ^j*ω0)+(θ^k*ω0))/2 := by
      rw [Real.dist_eq,abs_le]
      constructor
      · obtain ⟨a,haj,hja,hak,hka⟩ := hQpair j k
        dsimp [midpoint]
        have hgj := hgapExplicit j
        have hgk := hgapExplicit k
        linarith [haj,hja,hak,hka,hgj,hgk]
      · obtain ⟨a,haj,hja,hak,hka⟩ := hQpair j k
        dsimp [midpoint]
        have hgj := hgapExplicit j
        have hgk := hgapExplicit k
        linarith [haj,hja,hak,hka,hgj,hgk]
    exact lt_of_le_of_lt hdist (by linarith)
  obtain ⟨c,hmidlim⟩ := cauchySeq_tendsto_of_complete hmidCauchy
  have hwidthhalf : Tendsto (fun j : ℕ => (θ^j*ω0)/2) atTop (𝓝 0) := by
    simpa [mul_comm,div_eq_mul_inv] using hwidthlim.const_mul (1/2:ℝ)
  have hupperlim : Tendsto (fun j : ℕ => midpoint j+(θ^j*ω0)/2) atTop (𝓝 c) := by
    simpa using hmidlim.add hwidthhalf
  have hlowerlim : Tendsto (fun j : ℕ => midpoint j-(θ^j*ω0)/2) atTop (𝓝 c) := by
    simpa using hmidlim.sub hwidthhalf
  have hlimitlo (j : ℕ) : lo j≤c := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hupperlim
    filter_upwards [] with k
    obtain ⟨a,haj,hja,hak,hka⟩ := hQpair j k
    have hmidhi : midpoint k+(θ^k*ω0)/2=hi k := by
      dsimp [midpoint]
      rw [← hgapExplicit k]
      ring
    calc
      lo j≤hi k := le_trans haj hka
      _=midpoint k+(θ^k*ω0)/2 := hmidhi.symm
  have hlimithi (j : ℕ) : c≤hi j := by
    apply le_of_tendsto_of_tendsto hlowerlim tendsto_const_nhds
    filter_upwards [] with k
    obtain ⟨a,haj,hja,hak,hka⟩ := hQpair j k
    have hmidlo : midpoint k-(θ^k*ω0)/2=lo k := by
      dsimp [midpoint]
      rw [← hgapExplicit k]
      ring
    calc
      midpoint k-(θ^k*ω0)/2=lo k := hmidlo
      _≤hi j := le_trans hak hja
  refine ⟨lo,hi,c,hgapExplicit,hboundQ,hQpair,hmidCauchy,hmidlim,?_⟩
  intro j
  exact ⟨hlimitlo j,hlimithi j⟩

/-- Original bounded forced energy data give the fixed-top interval bounds at
any interior spatial point. The top of every interval is the source terminal
time `T`. -/
private theorem exists_degenerate_terminal_interval_packet_on_original_data
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (R0 b T F M : ℝ) (hR0 : 0 < R0) (hbT : b < T)
    (hF : 0 ≤ F) (hM : 0 ≤ M)
    (u f : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hEnergy : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall R0) b T u G)
    (hfmeas : AEStronglyMeasurable f
      (volume.restrict (PParabolic.euclideanBall R0 ×ˢ Ioo b T)))
    (hfBound : ∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall R0 ×ˢ Ioo b T), |f z|≤F)
    (heq : ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.euclideanBall R0 ×ˢ Ioo b T),
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val)
          (volume.restrict (PParabolic.euclideanBall R0 ×ˢ Ioo b T)) ∧
      Integrable (fun z => f z*φ.val z)
          (volume.restrict (PParabolic.euclideanBall R0 ×ˢ Ioo b T)) ∧
      (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z ∂volume.restrict
          (PParabolic.euclideanBall R0 ×ˢ Ioo b T)) =
        ∫ z, f z*φ.val z ∂volume.restrict (PParabolic.euclideanBall R0 ×ˢ Ioo b T))
    (huBound : ∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall R0 ×ˢ Ioo b T), |u z|≤M)
    (x0 : PParabolic.Space n) (hx0 : x0 ∈ PParabolic.euclideanBall R0) :
    ∃ (K cf θ ε σ R ω : ℝ) (lo hi : ℕ→ℝ) (c : ℝ),
      1<K ∧ 0<cf ∧ θ∈Ioo 0 1 ∧ ε∈Ioo 0 1 ∧ θ=1-ε/2 ∧
      0<σ ∧ 8*σ<1 ∧ K*θ^(2-p.val)*σ^p.val≤1 ∧ σ^p.val≤θ^(p.val-1) ∧
      0<R ∧ 0<ω ∧ F*R^p.val≤cf*ω^(p.val-1) ∧ 2*M≤ω ∧
      (∀ j, hi j-lo j=θ^j*ω) ∧
      (∀ j, ∀ᵐ z ∂volume.restrict
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*(σ^j*R)) ×ˢ
          Ioo (T-K*(θ^j*ω)^(2-p.val)*(σ^j*R)^p.val) T),
        lo j≤u z ∧ u z≤hi j) ∧
      (∀ j k, ∃ a : ℝ, lo j≤a ∧ a≤hi j ∧ lo k≤a ∧ a≤hi k) ∧
      CauchySeq (fun j => (lo j+hi j)/2) ∧
      Tendsto (fun j => (lo j+hi j)/2) atTop (𝓝 c) ∧
      (∀ j, lo j≤c ∧ c≤hi j) := by
  obtain ⟨K,cf,θ,ε,hK,hcf,hθ,hε,hθeq,hstep⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_degenerate_fixed_top_oscillation_exhaustion hn p hp
  obtain ⟨σ,q,hσ,h8σ,hscale,hforceScale,_hq,hqpos⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_degenerate_forced_iteration_scales hp hθ.1 hθ.2 hK
  let t : ℝ := (b+T)/2
  have ht : t∈Ioo b T := by dsimp [t]; constructor <;> linarith
  obtain ⟨R,ω,hR,hω,_hcompact,hBD,hforce,hamp,hH,hinterval,_htops⟩ :=
    PParabolic.Regularity.Internal.Comparison.exists_degenerate_starting_cylinder p hp R0 b T F K cf M
      hR0 hF (by linarith) hcf hM x0 hx0 t ht u huBound
  have hupper : t+K*ω^(2-p.val)*R^p.val<T := by
    have hmem := hinterval ⟨by linarith [hH],le_rfl⟩
    simpa only [Set.mem_Ioo] using hmem.2
  have hbottom : b<T-K*ω^(2-p.val)*R^p.val := by linarith [ht.1,hupper]
  have hBsub : PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R)⊆PParabolic.euclideanBall R0 :=
    subset_closure.trans hBD
  let Q0 : Set (PParabolic.Space n×ℝ) :=
    PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo (T-K*ω^(2-p.val)*R^p.val) T
  have hQsub : Q0⊆PParabolic.euclideanBall R0×ˢIoo b T := by
    intro z hz
    exact ⟨hBsub hz.1,⟨hbottom.trans hz.2.1,hz.2.2⟩⟩
  have hEnergy0 : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R))
      (T-K*ω^(2-p.val)*R^p.val) T u G :=
    (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict (h := hEnergy) hBsub (fun _ ht => ⟨hbottom.trans ht.1,ht.2⟩))
  have hfmeas0 : AEStronglyMeasurable f (volume.restrict Q0) :=
    hfmeas.mono_measure (Measure.restrict_mono hQsub le_rfl)
  have hfBound0 : ∀ᵐ z ∂volume.restrict Q0,|f z|≤F :=
    ae_mono (Measure.restrict_mono hQsub le_rfl) hfBound
  have huBound0 : ∀ᵐ z ∂volume.restrict Q0,|u z|≤M :=
    ae_mono (Measure.restrict_mono hQsub le_rfl) huBound
  have heq0 := PParabolic.Regularity.Internal.LocalEnergy.Weak.forced_equation_restrict_tests hQsub heq
  obtain ⟨lo,hi,c,hgap,hbounds,hpair,hcauchy,hmid,hcmem⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_degenerate_terminal_interval_packet_of_fixed_top_step hp
      K cf θ ε σ hK hcf hθ hε hθeq hσ h8σ hscale hforceScale hstep
      x0 R ω F M T hR hω hF hM hamp hforce u f G hEnergy0 hfmeas0 hfBound0
      heq0 (by
        change ∀ᵐ z ∂volume.restrict Q0,_
        exact huBound0)
  refine ⟨K,cf,θ,ε,σ,R,ω,lo,hi,c,hK,hcf,hθ,hε,hθeq,
    hσ,h8σ,hscale,hforceScale,hR,hω,hforce,hamp,?_,?_,hpair,hcauchy,hmid,hcmem⟩
  · exact hgap
  · intro j
    simpa only [PParabolic.Regularity.LocalEnergy.Hot.spatialBall, PParabolic.Analysis.spatialLength_eq_norm] using hbounds j

end Wiener.LocalEnergy.Weak



namespace Wiener.LocalEnergy.Weak
open Wiener.Evolution

/-- Space-time almost-everywhere data on an open cylinder have the expected
time sections on the actual open-time carrier. -/
private theorem ae_restricted_cylinder_sections
    {n : ℕ} (D : Set (PParabolic.Space n)) (b T : ℝ)
    (P : PParabolic.Space n×ℝ→Prop)
    (hP : ∀ᵐ z ∂volume.restrict (D×ˢIoo b T), P z) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, P (x,t.val) := by
  let μ : Measure (PParabolic.Space n) := PParabolic.FunctionSpaces.spatialMeasure D
  have hmeasure : μ.prod (volume.restrict (Ioo b T))=
      volume.restrict (D×ˢIoo b T) := by
    dsimp [μ,PParabolic.FunctionSpaces.spatialMeasure]
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
  have hprod : ∀ᵐ z ∂(μ.prod (volume.restrict (Ioo b T))), P z := by
    rw [hmeasure]
    exact hP
  have hmp := (MeasurePreserving.id μ).prod (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.timeInclusion_measurePreserving b T)
  have hsub : ∀ᵐ z ∂(μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)), P (z.1,z.2.val) :=
    hmp.quasiMeasurePreserving.ae hprod
  exact PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hsub

/-- Continuity transfers an almost-everywhere scalar bound to every point
of an open space-time region. -/
private theorem continuous_open_representative_abs_bound
    {n : ℕ} {U : Set (PParabolic.Space n×ℝ)} (hUopen : IsOpen U)
    (u : PParabolic.Space n×ℝ→ℝ) (M : ℝ)
    (v : U→ℝ) (hv : Continuous v)
    (hva : ∀ᵐ z ∂volume.restrict U, ∀ hz : z∈U, v ⟨z,hz⟩=u z)
    (hubound : ∀ᵐ z ∂volume.restrict U, |u z|≤M) :
    ∀ z hz, |v ⟨z,hz⟩|≤M := by
  let μ : Measure U := volume.comap (Subtype.val : U→PParabolic.Space n×ℝ)
  have hmap : Measure.map (Subtype.val : U→PParabolic.Space n×ℝ) μ=volume.restrict U :=
    map_comap_subtype_coe hUopen.measurableSet volume
  let : μ.IsOpenPosMeasure := Measure.IsOpenPosMeasure.comap volume
    hUopen.isOpenEmbedding_subtypeVal
  have hvaMap : ∀ᵐ z ∂Measure.map (Subtype.val : U→PParabolic.Space n×ℝ) μ,
      ∀ hz : z∈U, v ⟨z,hz⟩=u z := by rw [hmap]; exact hva
  have huboundMap : ∀ᵐ z ∂Measure.map (Subtype.val : U→PParabolic.Space n×ℝ) μ, |u z|≤M := by
    rw [hmap]
    exact hubound
  have hva' : ∀ᵐ z ∂μ, v z=u z.1 := by
    filter_upwards
      [((MeasurableEmbedding.subtype_coe hUopen.measurableSet).ae_map_iff.mp hvaMap)] with z hz
    exact hz z.2
  have hubound' : ∀ᵐ z ∂μ, |u z.1|≤M :=
    (MeasurableEmbedding.subtype_coe hUopen.measurableSet).ae_map_iff.mp huboundMap
  have hgood : ∀ᵐ z ∂μ, |v z|≤M := by
    filter_upwards [hva',hubound'] with z hz hvz
    rw [hz]
    exact hvz
  have hbadZero : μ {z : U | M < |v z|}=0 := by
    have hzero := ae_iff.mp hgood
    have hset : {z : U | M < |v z|}={z | ¬ |v z|≤M} := by
      ext z
      simp [not_le]
    rw [hset]
    exact hzero
  have hopen : IsOpen {z : U | M < |v z|} := by
    exact isOpen_Ioi.preimage (continuous_abs.comp hv)
  intro z hz
  by_contra hnot
  have hbad : M < |v ⟨z,hz⟩| := lt_of_not_ge hnot
  have hne : ({q : U | M < |v q|}).Nonempty := ⟨⟨z,hz⟩,hbad⟩
  exact (hopen.measure_ne_zero μ hne) hbadZero

/-- Bounded pointwise convergence on a finite measure space forces the
actual exponent-two eLp norm to tend to zero. -/
private theorem tendsto_eLpNorm_two_of_bounded_pointwise_zero
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} [IsFiniteMeasure μ] (f : ℕ→α→E)
    (hmeas : ∀ j, AEStronglyMeasurable (f j) μ) (C : ℝ) (hC : 0≤C)
    (hbound : ∀ j, ∀ᵐ x ∂μ, ‖f j x‖≤C)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun j => f j x) atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm (f j) 2 μ) atTop (𝓝 0) := by
  let p₂ : PParabolic.Exponent := ⟨2,by norm_num⟩
  have h := PParabolic.Existence.Internal.tendsto_eLpNorm_of_bounded_pointwise_zero p₂ f hmeas C hC hbound hlim
  simpa only [p₂,PParabolic.Exponent.q,ENNReal.ofReal_ofNat] using h

/-- The same bounded-convergence argument gives continuity of the actual
spatial L2 classes of a pointwise continuous family. -/
private theorem continuous_spatialL2_of_bounded
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (g : ℝ→α→ℝ) (hg : ∀ t, MemLp (g t) 2 μ) (C : ℝ) (hC : 0≤C)
    (hbound : ∀ t, ∀ᵐ x ∂μ, ‖g t x‖≤C)
    (hcont : ∀ᵐ x ∂μ, Continuous (fun t => g t x)) :
    Continuous (fun t => (hg t).toLp (g t)) := by
  apply continuous_iff_seqContinuous.mpr
  intro v t hvt
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
    (fun j => g (v j)) (fun j => hg (v j)) (g t) (hg t)).mpr
  simp only [Pi.sub_def]
  apply tendsto_eLpNorm_two_of_bounded_pointwise_zero
    (fun j x => g (v j) x-g t x)
    (fun j => ((hg (v j)).sub (hg t)).aestronglyMeasurable) (2*C) (by positivity)
  · intro j
    filter_upwards [hbound (v j),hbound t] with x hx ht
    exact (norm_sub_le _ _).trans (by linarith only [hx,ht])
  · filter_upwards [hcont] with x hx
    simpa only [Function.comp_def,sub_self] using ((hx.tendsto t).comp hvt).sub_const (g t x)

/-- A continuous bounded scalar function on a closed spatial-time cylinder
defines its literal local L2 path on the closed time interval. The proof uses
bounded pointwise convergence on the finite spatial measure. -/
private theorem continuous_bounded_terminal_cylinder_has_HPath
    {n : ℕ} {Y : Set (PParabolic.Space n)} {a T : ℝ}
    (hYopen : IsOpen Y) (hYbounded : Bornology.IsBounded Y) (haT : a<T)
    (W : (Y ×ˢ Icc a T) → ℝ) (hW : Continuous W)
    (C : ℝ) (hC : 0≤C)
    (hWbound : ∀ q, |W q|≤C) :
    ∃ L : PParabolic.FunctionSpaces.Evolution.HPath Y a T, ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a T,
      (fun x : Y => (L t : PParabolic.Space n→ℝ) x.1) =ᵐ[volume.comap (Subtype.val : Y→PParabolic.Space n)]
        fun x => W ⟨(x.1,t.val),⟨x.2,t.property⟩⟩ := by
  classical
  let μ : Measure (PParabolic.Space n) := PParabolic.FunctionSpaces.spatialMeasure Y
  let ν : Measure Y := volume.comap (Subtype.val : Y→PParabolic.Space n)
  let clamp : ℝ→Icc a T := fun t =>
    ⟨max a (min T t),⟨le_max_left _ _,max_le haT.le (min_le_left _ _)⟩⟩
  let g : ℝ→PParabolic.Space n→ℝ := fun t x =>
    if hx : x∈Y then W ⟨(x,(clamp t).val),⟨hx,(clamp t).property⟩⟩ else 0
  let gy : ℝ→Y→ℝ := fun t x => W ⟨(x.1,(clamp t).val),⟨x.2,(clamp t).property⟩⟩
  have hνuniv : ν Set.univ=volume Y := by
    dsimp [ν]
    rw [Measure.comap_apply _ Subtype.coe_injective
      (fun _ hs => (MeasurableEmbedding.subtype_coe hYopen.measurableSet).measurableSet_image' hs)
      volume MeasurableSet.univ]
    simp only [Set.image_univ,Subtype.range_coe_subtype,Set.ofPred_mem_eq]
  have hν : IsFiniteMeasure ν := ⟨by rw [hνuniv]; exact hYbounded.measure_lt_top⟩
  let : IsFiniteMeasure ν := hν
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hYbounded.measure_lt_top.ne
  have hmp : MeasurePreserving (Subtype.val : Y→PParabolic.Space n) ν μ := by
    refine ⟨measurable_subtype_coe,?_⟩
    dsimp [ν,μ,PParabolic.FunctionSpaces.spatialMeasure]
    exact map_comap_subtype_coe hYopen.measurableSet volume
  have hgycont (t : ℝ) : Continuous (gy t) := by
    have hmap : Continuous (fun y : Y =>
        (⟨(y.1, (clamp t).val),⟨y.2,(clamp t).property⟩⟩ : Y×ˢIcc a T)) := by
      apply (continuous_subtype_val.prodMk continuous_const).subtype_mk
    change Continuous (fun y : Y => W
      ⟨(y.1,(clamp t).val),⟨y.2,(clamp t).property⟩⟩)
    exact hW.comp hmap
  have hmemY (t : ℝ) : MemLp (gy t) 2 ν := by
    apply MemLp.of_bound (hgycont t).aestronglyMeasurable C
    exact Eventually.of_forall (fun x => by
        simpa only [Real.norm_eq_abs] using hWbound
          (⟨(x.1,(clamp t).val),⟨x.2,(clamp t).property⟩⟩ : Y×ˢIcc a T))
  have hg (t : ℝ) : MemLp (g t) 2 μ := by
    rw [← hmp.map_eq]
    change MemLp (fun x : PParabolic.Space n => g t x) 2
      (Measure.map (Subtype.val : Y→PParabolic.Space n) ν)
    apply (MeasurableEmbedding.subtype_coe hYopen.measurableSet).memLp_map_measure_iff.mpr
    have hcomp : (fun x : Y => g t x.1)=gy t := by
      funext x
      simp [g,gy]
    change MemLp (fun x : Y => g t x.1) 2 ν
    rw [hcomp]
    exact hmemY t
  have hbound (t : ℝ) : ∀ᵐ x ∂μ, ‖g t x‖≤C := by
    filter_upwards [ae_restrict_mem hYopen.measurableSet] with x hx
    simp only [g,dif_pos hx,Real.norm_eq_abs]
    exact hWbound ⟨(x,(clamp t).val),⟨hx,(clamp t).property⟩⟩
  have hpoint : ∀ᵐ x ∂μ, Continuous (fun t : ℝ => g t x) := by
    filter_upwards [ae_restrict_mem hYopen.measurableSet] with x hx
    have htime : Continuous (fun s : ℝ => (clamp s).val) :=
      continuous_const.max (continuous_const.min continuous_id)
    have hmap : Continuous (fun s : ℝ =>
        (⟨(x,(clamp s).val),⟨hx,(clamp s).property⟩⟩ : Y×ˢIcc a T)) := by
      apply (continuous_const.prodMk htime).subtype_mk
    have hfun : (fun s : ℝ => g s x) =
        (fun s : ℝ => W ⟨(x,(clamp s).val),⟨hx,(clamp s).property⟩⟩) := by
      funext s
      simp [g,hx]
    rw [hfun]
    exact hW.comp hmap
  have hLp : Continuous (fun t : ℝ => (hg t).toLp (g t)) :=
    continuous_spatialL2_of_bounded μ g hg C hC hbound hpoint
  have hclamp (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a T) : (clamp t.val).val=t.val := by
    dsimp [clamp]
    rw [min_eq_right t.property.2, max_eq_right t.property.1]
  let L : PParabolic.FunctionSpaces.Evolution.HPath Y a T := ⟨fun t => (hg t.val).toLp (g t.val),
    hLp.comp continuous_subtype_val⟩
  refine ⟨L,?_⟩
  intro t
  have hraw : ∀ᵐ x ∂ν, (hg t.val).toLp (g t.val) x.1 = g t.val x.1 :=
    hmp.quasiMeasurePreserving.ae ((hg t.val).coeFn_toLp)
  filter_upwards [hraw] with x hx
  change (hg t.val).toLp (g t.val) x.1 = W ⟨(x.1,t.val),⟨x.2,t.property⟩⟩
  rw [hx]
  simp [g,hclamp]

/-- Every time slice of a continuous cylinder representative agrees almost
everywhere with a given continuous L² path when the interior and endpoint
representatives agree. -/
theorem _root_.PParabolic.FunctionSpaces.Evolution.ae_eq_hPath_slices_of_continuousOn_of_ae_eq
    {n : ℕ} {D : Set (PParabolic.Space n)} {τ T : ℝ}
    (hDopen : IsOpen D) (hDbounded : Bornology.IsBounded D) (hτT : τ < T)
    (F : PParabolic.Space n × ℝ → ℝ)
    (hFcont : ContinuousOn F (D ×ˢ Icc τ T)) (C : ℝ) (hC : 0 ≤ C)
    (hFbound : ∀ x ∈ D, ∀ t ∈ Icc τ T, |F (x,t)| ≤ C)
    (P : PParabolic.FunctionSpaces.Evolution.HPath D τ T)
    (hFrep : ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time τ T ∂
      PParabolic.FunctionSpaces.Evolution.timeMeasure τ T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        F (x,t.val) = P.interior t x)
    (hFinitial : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      F (x,τ) = P (PParabolic.FunctionSpaces.Evolution.initialTime hτT) x)
    (hFterminal : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      F (x,T) = P (PParabolic.FunctionSpaces.Evolution.terminalTime hτT) x) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime τ T,
      (fun x => F (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] P t := by
  classical
  let Q : Set (PParabolic.Space n × ℝ) := D ×ˢ Icc τ T
  let W : Q → ℝ := fun q => F q.1
  have hW : Continuous W := by
    change Continuous (fun q : Q => F q.1)
    exact continuousOn_iff_continuous_domRestrict.mp hFcont
  have hWbound : ∀ q, |W q| ≤ C := by
    rintro ⟨⟨x,t⟩,hx,ht⟩
    exact hFbound x hx t ht
  obtain ⟨L,hL⟩ := continuous_bounded_terminal_cylinder_has_HPath
    hDopen hDbounded hτT W hW C hC hWbound
  have hLrep (t : PParabolic.FunctionSpaces.Evolution.ClosedTime τ T) :
      (fun x => (L t : PParabolic.Space n → ℝ) x) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D] (fun x => F (x,t.val)) := by
    apply (ae_restrict_iff_subtype hDopen.measurableSet).2
    filter_upwards [hL t] with x hx
    exact hx
  have hLeq : ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time τ T ∂
      PParabolic.FunctionSpaces.Evolution.timeMeasure τ T,
      L.interior t = P.interior t := by
    filter_upwards [hFrep] with t ht
    apply Lp.ext
    filter_upwards [hLrep (PParabolic.FunctionSpaces.Evolution.Time.toClosed t), ht]
        with x hx hPx
    exact hx.trans hPx
  let δ : PParabolic.FunctionSpaces.Evolution.Time τ T → ℝ := fun t =>
    dist (L.interior t) (P.interior t)
  have hδcont : Continuous δ :=
    (continuous_dist.comp (L.continuous_interior.prodMk P.continuous_interior))
  have hδAE : ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time τ T ∂
      PParabolic.FunctionSpaces.Evolution.timeMeasure τ T, δ t ≤ 0 := by
    filter_upwards [hLeq] with t ht
    simp [δ, ht]
  have hδall : ∀ t : PParabolic.FunctionSpaces.Evolution.Time τ T, δ t ≤ 0 :=
    PParabolic.FunctionSpaces.Evolution.le_of_continuous_of_ae_le_timeMeasure
      δ (fun _ => 0) hδcont continuous_const hδAE
  have hLint (t : PParabolic.FunctionSpaces.Evolution.Time τ T) :
      L.interior t = P.interior t := by
    apply dist_eq_zero.mp
    exact le_antisymm (hδall t) (dist_nonneg)
  have hLinitial : L (PParabolic.FunctionSpaces.Evolution.initialTime hτT) =
      P (PParabolic.FunctionSpaces.Evolution.initialTime hτT) := by
    apply Lp.ext
    filter_upwards [hLrep (PParabolic.FunctionSpaces.Evolution.initialTime hτT), hFinitial]
        with x hx hq
    exact hx.trans hq
  have hLterminal : L (PParabolic.FunctionSpaces.Evolution.terminalTime hτT) =
      P (PParabolic.FunctionSpaces.Evolution.terminalTime hτT) := by
    apply Lp.ext
    filter_upwards [hLrep (PParabolic.FunctionSpaces.Evolution.terminalTime hτT), hFterminal]
        with x hx hq
    exact hx.trans hq
  intro t
  by_cases htτ : t.val = τ
  · have hteq : t = PParabolic.FunctionSpaces.Evolution.initialTime hτT := by
      apply Subtype.ext
      exact htτ
    have hLpAE : (fun x => (L t : PParabolic.Space n → ℝ) x) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D] P t := by
      rw [hteq, hLinitial]
    exact (hLrep t).symm.trans hLpAE
  · by_cases htT : t.val = T
    · have hteq : t = PParabolic.FunctionSpaces.Evolution.terminalTime hτT := by
        apply Subtype.ext
        exact htT
      have hLpAE : (fun x => (L t : PParabolic.Space n → ℝ) x) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure D] P t := by
        rw [hteq, hLterminal]
      exact (hLrep t).symm.trans hLpAE
    · have htlo : τ < t.val := lt_of_le_of_ne t.property.1 (Ne.symm htτ)
      have hthi : t.val < T := lt_of_le_of_ne t.property.2 htT
      let s : PParabolic.FunctionSpaces.Evolution.Time τ T := ⟨t.val,htlo,hthi⟩
      have hteq : PParabolic.FunctionSpaces.Evolution.Time.toClosed s = t := by
        apply Subtype.ext
        rfl
      have hLpAE : (fun x => (L t : PParabolic.Space n → ℝ) x) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure D] P t := by
        rw [← hteq]
        have hLp : L (PParabolic.FunctionSpaces.Evolution.Time.toClosed s) =
            P (PParabolic.FunctionSpaces.Evolution.Time.toClosed s) := hLint s
        have hfun := congrArg (fun g : PParabolic.FunctionSpaces.ValueLp D =>
          (g : PParabolic.Space n → ℝ)) hLp
        exact Filter.EventuallyEq.of_eq hfun
      exact (hLrep t).symm.trans hLpAE
end Wiener.LocalEnergy.Weak



namespace Wiener.LocalEnergy.Weak

/-- Every point in a sufficiently small terminal cylinder is close to its
common terminal value. This is the inside continuity estimate at a terminal
point, with the source's fixed top `T`. -/
private theorem terminal_packet_limit_controls_interior_approach
    {n : ℕ} (p : PParabolic.Exponent) (T K θ σ R ω : ℝ)
    (hK : 0<K) (hθ : θ∈Ioo 0 1) (hσ : 0<σ) (hR : 0<R) (hω : 0<ω)
    (Y : Set (PParabolic.Space n)) (x : PParabolic.Space n) (hx : x∈Y)
    (lo hi : Y→ℕ→ℝ) (c : Y→ℝ)
    (hwidth : ∀ y j, hi y j-lo y j=θ^j*ω)
    (hcmem : ∀ y j, lo y j≤c y ∧ c y≤hi y j)
    (U : Set (PParabolic.Space n×ℝ)) (v : U→ℝ)
    (hU : ∀ (y : Y) (j : ℕ), PParabolic.Regularity.LocalEnergy.Hot.spatialBall y.1 (8*(σ^j*R)) ×ˢ
      Ioo (T-K*(θ^j*ω)^(2-p.val)*(σ^j*R)^p.val) T ⊆ U)
    (hboundsPoint : ∀ (y : Y) (j : ℕ) (z : PParabolic.Space n×ℝ)
      (hz : z∈PParabolic.Regularity.LocalEnergy.Hot.spatialBall y.1 (8*(σ^j*R)) ×ˢ
        Ioo (T-K*(θ^j*ω)^(2-p.val)*(σ^j*R)^p.val) T),
      lo y j≤v ⟨z,hU y j hz⟩ ∧ v ⟨z,hU y j hz⟩≤hi y j)
    (ε : ℝ) (hε : 0<ε) :
    ∃ r H : ℝ, 0<r ∧ 0<H ∧
      (∀ z : PParabolic.Space n×ℝ, PParabolic.spatialLength (z.1-x)<r → T-H<z.2 → z.2<T →
        ∃ hzU : z∈U, |v ⟨z,hzU⟩-c ⟨x,hx⟩|<ε) := by
  have hpow : Tendsto (fun j : ℕ => θ^j*ω) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ.1.le hθ.2).mul_const ω
  obtain ⟨j,hj⟩ := Filter.Eventually.exists
    (hpow.eventually (Iio_mem_nhds hε))
  let r : ℝ := 8*(σ^j*R)
  let H : ℝ := K*(θ^j*ω)^(2-p.val)*(σ^j*R)^p.val
  have hr : 0<r := by dsimp [r]; positivity
  have hH : 0<H := by
    dsimp [H]
    exact mul_pos (mul_pos hK (Real.rpow_pos_of_pos
      (mul_pos (pow_pos hθ.1 j) hω) (2-p.val)))
      (Real.rpow_pos_of_pos (mul_pos (pow_pos hσ j) hR) p.val)
  refine ⟨r,H,hr,hH,?_⟩
  intro z hxlen httop hbelow
  have hzpacket : z∈PParabolic.Regularity.LocalEnergy.Hot.spatialBall (⟨x,hx⟩ : Y).1 (8*(σ^j*R)) ×ˢ
      Ioo (T-K*(θ^j*ω)^(2-p.val)*(σ^j*R)^p.val) T := by
    refine ⟨hxlen,?_⟩
    simpa only [H] using ⟨httop,hbelow⟩
  have hzU := hU ⟨x,hx⟩ j hzpacket
  have hb := hboundsPoint ⟨x,hx⟩ j z hzpacket
  have hc := hcmem ⟨x,hx⟩ j
  have hw := hwidth ⟨x,hx⟩ j
  have hdiff : |v ⟨z,hzU⟩-c ⟨x,hx⟩|≤θ^j*ω := by
    rw [abs_le]
    constructor <;> linarith [hb.1,hb.2,hc.1,hc.2,hw]
  exact ⟨hzU,lt_of_le_of_lt hdiff hj⟩

end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak

private theorem terminal_spatialLength_sub_triangle {n : ℕ}
    (x y z : PParabolic.Space n) :
    PParabolic.spatialLength (x-z) ≤ PParabolic.spatialLength (x-y)+PParabolic.spatialLength (y-z) := by
  simp only [PParabolic.Analysis.spatialLength_eq_norm]
  have hh := norm_add_le (PParabolic.HilbertVec.ofVecL n (x-y))
    (PParabolic.HilbertVec.ofVecL n (y-z))
  rw [← map_add,sub_add_sub_cancel] at hh
  exact hh

/-- In dimension at least two and for p > 2, for bounded energy solutions on a ball cylinder with
bounded almost-everywhere strongly measurable forcing, one choice of constants and radii gives
fixed-top interval bounds at every center in an open spatial neighborhood. -/
private theorem exists_uniform_degenerate_terminal_packets_on_original_data
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (R0 b T F M : ℝ) (hR0 : 0 < R0) (hbT : b < T)
    (hF : 0 ≤ F) (hM : 0 ≤ M)
    (u f : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hEnergy : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall R0) b T u G)
    (hfmeas : AEStronglyMeasurable f
      (volume.restrict (PParabolic.euclideanBall R0 ×ˢ Ioo b T)))
    (hfBound : ∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall R0 ×ˢ Ioo b T), |f z|≤F)
    (heq : ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.euclideanBall R0 ×ˢ Ioo b T),
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val)
          (volume.restrict (PParabolic.euclideanBall R0 ×ˢ Ioo b T)) ∧
      Integrable (fun z => f z*φ.val z)
          (volume.restrict (PParabolic.euclideanBall R0 ×ˢ Ioo b T)) ∧
      (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z ∂volume.restrict
          (PParabolic.euclideanBall R0 ×ˢ Ioo b T)) =
        ∫ z, f z*φ.val z ∂volume.restrict (PParabolic.euclideanBall R0 ×ˢ Ioo b T))
    (huBound : ∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall R0 ×ˢ Ioo b T), |u z|≤M)
    (x0 : PParabolic.Space n) (hx0 : x0∈PParabolic.euclideanBall R0) :
    ∃ (K cf θ ε σ R ω : ℝ),
      1<K ∧ 0<cf ∧ θ∈Ioo 0 1 ∧ ε∈Ioo 0 1 ∧ θ=1-ε/2 ∧
      0<σ ∧ 8*σ<1 ∧ K*θ^(2-p.val)*σ^p.val≤1 ∧ σ^p.val≤θ^(p.val-1) ∧
      0<R ∧ 0<ω ∧ F*R^p.val≤cf*ω^(p.val-1) ∧ 2*M≤ω ∧
      b<T-K*ω^(2-p.val)*R^p.val ∧
      ∃ (Y : Set (PParabolic.Space n)) (_hYopen : IsOpen Y),
        x0∈Y ∧
        ∃ (lo hi : Y→ℕ→ℝ) (c : Y→ℝ),
          (∀ y j, hi y j-lo y j=θ^j*ω) ∧
          (∀ y j, ∀ᵐ z ∂volume.restrict
            (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y.1 (8*(σ^j*R)) ×ˢ
              Ioo (T-K*(θ^j*ω)^(2-p.val)*(σ^j*R)^p.val) T),
            lo y j≤u z ∧ u z≤hi y j) ∧
          (∀ y j, lo y j≤c y ∧ c y≤hi y j) ∧
          (∀ (y : Y) (j : ℕ), PParabolic.Regularity.LocalEnergy.Hot.spatialBall y.1 (8*(σ^j*R)) ×ˢ
            Ioo (T-K*(θ^j*ω)^(2-p.val)*(σ^j*R)^p.val) T ⊆
              PParabolic.euclideanBall R0 ×ˢ Ioo b T) := by
  obtain ⟨K,cf,θ,ε,hK,hcf,hθ,hε,hθeq,hstep⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_degenerate_fixed_top_oscillation_exhaustion hn p hp
  obtain ⟨σ,q,hσ,h8σ,hscale,hforceScale,_hq,hqpos⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_degenerate_forced_iteration_scales hp hθ.1 hθ.2 hK
  let t : ℝ := (b+T)/2
  have ht : t∈Ioo b T := by dsimp [t]; constructor <;> linarith
  obtain ⟨Rbase,ω,hRbase,hω,_hcompact,hBD,hforce,hamp,hH,hinterval,_htops⟩ :=
    PParabolic.Regularity.Internal.Comparison.exists_degenerate_starting_cylinder p hp R0 b T F K cf M
      hR0 hF (by linarith) hcf hM x0 hx0 t ht u huBound
  have hupper : t+K*ω^(2-p.val)*Rbase^p.val<T := by
    have hmem := hinterval ⟨by linarith [hH],le_rfl⟩
    simpa only [Set.mem_Ioo] using hmem.2
  have hbottomBase : b<T-K*ω^(2-p.val)*Rbase^p.val := by linarith [ht.1,hupper]
  let R := Rbase/4
  have hR : 0<R := by dsimp [R]; positivity
  have hRle : R≤Rbase := by dsimp [R]; linarith
  have hpow : R^p.val≤Rbase^p.val :=
    Real.rpow_le_rpow hR.le hRle p.pos.le
  have hforceSmall : F*R^p.val≤cf*ω^(p.val-1) := by
    exact le_trans (mul_le_mul_of_nonneg_left hpow hF) hforce
  have htopSmall : K*ω^(2-p.val)*R^p.val ≤ K*ω^(2-p.val)*Rbase^p.val := by
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  have hbottom : b<T-K*ω^(2-p.val)*R^p.val := by linarith
  let Y : Set (PParabolic.Space n) := PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 Rbase
  have hYopen : IsOpen Y := PParabolic.Regularity.Internal.LocalEnergy.Hot.isOpen_spatialBall x0 Rbase
  have hxY : x0∈Y := by
    change PParabolic.spatialLength (x0-x0)<Rbase
    simp [PParabolic.Analysis.spatialLength_eq_norm]
    exact hRbase
  have hsmallBall (y : Y) : PParabolic.Regularity.LocalEnergy.Hot.spatialBall y.1 (8*R)⊆PParabolic.euclideanBall R0 := by
    intro z hz
    have hzy : PParabolic.spatialLength (z-y.1)<2*Rbase := by
      change PParabolic.spatialLength (z-y.1)<8*R at hz
      dsimp [R] at hz
      nlinarith [hz]
    have hyx : PParabolic.spatialLength (y.1-x0)<Rbase := y.property
    have htri := terminal_spatialLength_sub_triangle z y.1 x0
    have hzbig : PParabolic.spatialLength (z-x0)<8*Rbase := by
      calc
        PParabolic.spatialLength (z-x0) ≤ PParabolic.spatialLength (z-y.1)+PParabolic.spatialLength (y.1-x0) := htri
        _ < 3*Rbase := by linarith
        _ < 8*Rbase := by nlinarith [hRbase]
    exact hBD (subset_closure hzbig)
  have htimeSubset : Ioo (T-K*ω^(2-p.val)*R^p.val) T⊆Ioo b T := by
    intro s hs
    exact ⟨hbottom.trans hs.1,hs.2⟩
  have hQsub (y : Y) :
      PParabolic.Regularity.LocalEnergy.Hot.spatialBall y.1 (8*R) ×ˢ Ioo (T-K*ω^(2-p.val)*R^p.val) T ⊆
        PParabolic.euclideanBall R0 ×ˢ Ioo b T := by
    intro z hz
    exact ⟨hsmallBall y hz.1,htimeSubset hz.2⟩
  have hPacket (y : Y) :
      ∃ lo hi : ℕ→ℝ, ∃ c : ℝ,
        (∀ j,hi j-lo j=θ^j*ω) ∧
        (∀ j,∀ᵐ z ∂volume.restrict
          (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y.1 (8*(σ^j*R)) ×ˢ
            Ioo (T-K*(θ^j*ω)^(2-p.val)*(σ^j*R)^p.val) T),
          lo j≤u z ∧ u z≤hi j) ∧
        (∀ j,lo j≤c ∧ c≤hi j) := by
    let Q0 : Set (PParabolic.Space n×ℝ) :=
      PParabolic.Regularity.LocalEnergy.Hot.spatialBall y.1 (8*R) ×ˢ Ioo (T-K*ω^(2-p.val)*R^p.val) T
    have hBsub := hsmallBall y
    have hEnergy0 : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y.1 (8*R))
        (T-K*ω^(2-p.val)*R^p.val) T u G :=
      (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict (h := hEnergy) hBsub (fun _ ht => ⟨hbottom.trans ht.1,ht.2⟩))
    have hfmeas0 : AEStronglyMeasurable f (volume.restrict Q0) := by
      exact hfmeas.mono_measure (Measure.restrict_mono (hQsub y) le_rfl)
    have hfBound0 : ∀ᵐ z ∂volume.restrict Q0,|f z|≤F :=
      ae_mono (Measure.restrict_mono (hQsub y) le_rfl) hfBound
    have huBound0 : ∀ᵐ z ∂volume.restrict Q0,|u z|≤M :=
      ae_mono (Measure.restrict_mono (hQsub y) le_rfl) huBound
    have heq0 := PParabolic.Regularity.Internal.LocalEnergy.Weak.forced_equation_restrict_tests (hQsub y) heq
    obtain ⟨lo,hi,c,hgap,hbounds,_hpair,_hcauchy,_hmid,hcmem⟩ :=
      PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_degenerate_terminal_interval_packet_of_fixed_top_step hp
        K cf θ ε σ hK hcf hθ hε hθeq hσ h8σ hscale hforceScale hstep
        y.1 R ω F M T hR hω hF hM hamp hforceSmall u f G hEnergy0
        hfmeas0 hfBound0 heq0 (by
          change ∀ᵐ z ∂volume.restrict Q0,_
          exact huBound0)
    refine ⟨lo,hi,c,hgap,?_,hcmem⟩
    intro j
    exact hbounds j
  choose lo hi c hwidth hbounds hcmem using hPacket
  let Rj : ℕ → ℝ := fun j => σ^j*R
  let ωj : ℕ → ℝ := fun j => θ^j*ω
  let Hj : ℕ → ℝ := fun j => K*(ωj j)^(2-p.val)*(Rj j)^p.val
  let ρ : ℝ := θ^(2-p.val)*σ^p.val
  have hKpos : 0<K := by linarith [hK]
  have hρpos : 0<ρ := by
    dsimp [ρ]
    exact mul_pos (Real.rpow_pos_of_pos hθ.1 _) (Real.rpow_pos_of_pos hσ _)
  have hKρ : K*ρ≤1 := by simpa only [ρ,mul_assoc] using hscale
  have hρlt : ρ<1 := by
    by_contra hnot
    have hρone : 1≤ρ := le_of_not_gt hnot
    have hmul : K≤K*ρ := by
      nlinarith [mul_nonneg hKpos.le (sub_nonneg.mpr hρone)]
    nlinarith [hKρ,hK,hmul]
  have hRjpos (j : ℕ) : 0<Rj j := by dsimp [Rj]; positivity
  have hωjpos (j : ℕ) : 0<ωj j := by
    dsimp [ωj]
    exact mul_pos (pow_pos hθ.1 j) hω
  have hRjrec (j : ℕ) : Rj (j+1)=σ*Rj j := by
    dsimp [Rj]
    rw [pow_succ]
    ring
  have hωjrec (j : ℕ) : ωj (j+1)=θ*ωj j := by
    dsimp [ωj]
    rw [pow_succ]
    ring
  have hHrec (j : ℕ) : Hj (j+1)=Hj j*ρ := by
    dsimp [Hj]
    rw [hωjrec,hRjrec]
    rw [Real.mul_rpow hθ.1.le (hωjpos j).le,
      Real.mul_rpow hσ.le (hRjpos j).le]
    dsimp [ρ]
    ring
  have hH0 : Hj 0=K*ω^(2-p.val)*R^p.val := by simp [Hj,Rj,ωj]
  have hHpos (j : ℕ) : 0<Hj j := by
    dsimp [Hj]
    exact mul_pos (mul_pos hKpos (Real.rpow_pos_of_pos (hωjpos j) _))
      (Real.rpow_pos_of_pos (hRjpos j) _)
  have hHle (j : ℕ) : Hj j≤Hj 0 := by
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
        rw [hHrec]
        exact (mul_le_of_le_one_right (hHpos j).le hρlt.le).trans ih
  have hscope : ∀ (y : Y) (j : ℕ), PParabolic.Regularity.LocalEnergy.Hot.spatialBall y.1 (8*(σ^j*R)) ×ˢ
      Ioo (T-K*(θ^j*ω)^(2-p.val)*(σ^j*R)^p.val) T ⊆
        PParabolic.euclideanBall R0 ×ˢ Ioo b T := by
    intro y j z hz
    have hsig : σ^j≤1 := pow_le_one₀ hσ.le (by nlinarith [h8σ])
    have hRjle : Rj j≤R := by
      dsimp [Rj]
      simpa only [mul_comm] using mul_le_of_le_one_right hR.le hsig
    have hspace : PParabolic.Regularity.LocalEnergy.Hot.spatialBall y.1 (8*Rj j)⊆PParabolic.Regularity.LocalEnergy.Hot.spatialBall y.1 (8*R) := by
      apply PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_mono
      exact mul_le_mul_of_nonneg_left hRjle (by norm_num)
    have hheight : Hj j≤K*ω^(2-p.val)*R^p.val := by
      rw [hH0] at hHle
      exact hHle j
    have hbottomJ : b<T-Hj j := by
      have hbottomBase : b<T-Hj 0 := by simpa [hH0] using hbottom
      have htime : T-Hj 0≤T-Hj j := by linarith [hHle j]
      exact lt_of_lt_of_le hbottomBase htime
    have htime : T-K*(θ^j*ω)^(2-p.val)*(σ^j*R)^p.val = T-Hj j := by
      simp [Hj,Rj,ωj]
    refine ⟨hsmallBall y (hspace hz.1),?_⟩
    rw [htime] at hz
    exact ⟨hbottomJ.trans hz.2.1,hz.2.2⟩
  refine ⟨K,cf,θ,ε,σ,R,ω,hK,hcf,hθ,hε,hθeq,hσ,h8σ,hscale,hforceScale,
    hR,hω,hforceSmall,hamp,hbottom,Y,hYopen,hxY,lo,hi,c,hwidth,hbounds,hcmem,hscope⟩

end Wiener.LocalEnergy.Weak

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

/-- Shrinking interval bounds for the same value almost everywhere on overlapping fixed-top
cylinders give continuity at the given center of the terminal value lying in every interval. -/
private theorem continuousAt_terminal_packet_limit
    {n : ℕ} (p : PParabolic.Exponent) (T K θ σ R ω : ℝ)
    (hK : 0<K) (hθ : θ∈Ioo 0 1) (hσ : 0<σ) (hR : 0<R) (hω : 0<ω)
    (Y : Set (PParabolic.Space n)) (x0 : PParabolic.Space n) (hx0 : x0∈Y)
    (u : PParabolic.Space n × ℝ → ℝ) (lo hi : Y→ℕ→ℝ) (c : Y→ℝ)
    (hwidth : ∀ y j, hi y j-lo y j=θ^j*ω)
    (hbounds : ∀ y j, ∀ᵐ z ∂volume.restrict
      (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y.1 (8*(σ^j*R)) ×ˢ
        Ioo (T-K*(θ^j*ω)^(2-p.val)*(σ^j*R)^p.val) T),
      lo y j≤u z ∧ u z≤hi y j)
    (hcmem : ∀ y j, lo y j≤c y ∧ c y≤hi y j) :
    ContinuousAt c ⟨x0,hx0⟩ := by
  have hθpow : Tendsto (fun j : ℕ => θ^j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hθ.1.le hθ.2
  have hwidthLim : Tendsto (fun j : ℕ => 2*(θ^j*ω)) atTop (𝓝 0) := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using hθpow.mul_const (2*ω)
  apply Metric.continuousAt_iff.mpr
  intro δ hδ
  have hsmall : ∀ᶠ j : ℕ in atTop, 2*(θ^j*ω)<δ :=
    hwidthLim.eventually (Iio_mem_nhds hδ)
  obtain ⟨j,hj⟩ := Filter.Eventually.exists hsmall
  let rj : ℝ := σ^j*R
  let Hj : ℝ := K*(θ^j*ω)^(2-p.val)*rj^p.val
  have hrj : 0<rj := by dsimp [rj]; positivity
  have hHj : 0<Hj := by
    dsimp [Hj]
    exact mul_pos (mul_pos hK
      (Real.rpow_pos_of_pos (mul_pos (pow_pos hθ.1 j) hω) (2-p.val)))
      (Real.rpow_pos_of_pos hrj p.val)
  let Q (y : Y) : Set (PParabolic.Space n×ℝ) :=
    PParabolic.Regularity.LocalEnergy.Hot.spatialBall y.1 (8*rj) ×ˢ Ioo (T-Hj) T
  have hQopen (y : Y) : IsOpen (Q y) :=
    (PParabolic.Regularity.Internal.LocalEnergy.Hot.isOpen_spatialBall y.1 (8*rj)).prod isOpen_Ioo
  have hcommon (y : Y) (hy : PParabolic.spatialLength (y.1-x0)<8*rj) :
      (x0,T-Hj/2)∈Q ⟨x0,hx0⟩ ∩ Q y := by
    have hxSelf : PParabolic.spatialLength (x0-x0)<8*rj := by
      simp [PParabolic.Analysis.spatialLength_eq_norm]
      positivity
    have hxY : PParabolic.spatialLength (x0-y.1)<8*rj := by
      have hsymm : PParabolic.spatialLength (x0-y.1)=PParabolic.spatialLength (y.1-x0) := by
        rw [show x0-y.1 = -(y.1-x0) by abel, PParabolic.Analysis.spatialLength_eq_norm, PParabolic.Analysis.spatialLength_eq_norm]
        have hneg : PParabolic.HilbertVec.ofVec (-(y.1-x0)) = -PParabolic.HilbertVec.ofVec (y.1-x0) := by
          apply PiLp.ext
          intro i
          rfl
        rw [hneg, norm_neg]
      rw [hsymm]
      exact hy
    have ht : T-Hj/2∈Ioo (T-Hj) T := by
      constructor <;> linarith [hHj]
    exact ⟨⟨hxSelf,ht⟩,⟨hxY,ht⟩⟩
  let C : ℝ := max 1 ‖PParabolic.HilbertVec.ofVecL n‖
  have hCpos : 0<C := by dsimp [C]; positivity
  have hCop : ‖PParabolic.HilbertVec.ofVecL n‖≤C := le_max_right _ _
  refine ⟨8*rj/C, div_pos (by positivity) hCpos,?_⟩
  intro y hy
  have hdist : dist y.1 x0 < 8*rj/C := by
    change dist y.1 x0 < 8*rj/C at hy
    exact hy
  have hspatial_le : PParabolic.spatialLength (y.1-x0) ≤
      ‖PParabolic.HilbertVec.ofVecL n‖ * dist y.1 x0 := by
    rw [PParabolic.Analysis.spatialLength_eq_norm]
    change ‖PParabolic.HilbertVec.ofVecL n (y.1-x0)‖ ≤
      ‖PParabolic.HilbertVec.ofVecL n‖ * dist y.1 x0
    rw [dist_eq_norm]
    exact (PParabolic.HilbertVec.ofVecL n).le_opNorm (y.1-x0)
  have hprod : C*dist y.1 x0 < 8*rj := by
    rw [lt_div_iff₀ hCpos] at hdist
    nlinarith [hdist]
  have hspatial : PParabolic.spatialLength (y.1-x0)<8*rj := by
    apply lt_of_le_of_lt hspatial_le
    apply lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right hCop dist_nonneg)
    simpa only [mul_comm] using hprod
  let O : Set (PParabolic.Space n×ℝ) := Q ⟨x0,hx0⟩ ∩ Q y
  have hOne : volume O≠0 :=
    (hQopen ⟨x0,hx0⟩).inter (hQopen y) |>.measure_ne_zero volume
      ⟨(x0,T-Hj/2),hcommon y hspatial⟩
  have hboundXQ : ∀ᵐ z ∂volume.restrict (Q ⟨x0,hx0⟩),
      lo ⟨x0,hx0⟩ j≤u z∧u z≤hi ⟨x0,hx0⟩ j := by
    simpa [Q,rj,Hj] using hbounds ⟨x0,hx0⟩ j
  have hboundX : ∀ᵐ z ∂volume.restrict O,
      lo ⟨x0,hx0⟩ j≤u z∧u z≤hi ⟨x0,hx0⟩ j :=
    ae_mono (Measure.restrict_mono (show O⊆Q ⟨x0,hx0⟩ from Set.inter_subset_left) le_rfl)
      hboundXQ
  have hboundYQ : ∀ᵐ z ∂volume.restrict (Q y),
      lo y j≤u z∧u z≤hi y j := by
    simpa [Q,rj,Hj] using hbounds y j
  have hboundY : ∀ᵐ z ∂volume.restrict O,
      lo y j≤u z∧u z≤hi y j :=
    ae_mono (Measure.restrict_mono (show O⊆Q y from Set.inter_subset_right) le_rfl)
      hboundYQ
  obtain ⟨z,_hz,hz⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hOne
    (hboundX.and hboundY)
  have hcx := hcmem ⟨x0,hx0⟩ j
  have hcy := hcmem y j
  have hgapX := hwidth ⟨x0,hx0⟩ j
  have hgapY := hwidth y j
  have hdistVal : dist (c y) (c ⟨x0,hx0⟩)≤2*(θ^j*ω) := by
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith [hz.1.1,hz.1.2,hz.2.1,hz.2.2,hcx.1,hcx.2,hcy.1,hcy.2,hgapX,hgapY]
  exact lt_of_le_of_lt hdistVal hj


/-- A continuous representative carries every essential interval bound to all
points of the corresponding open cylinder. -/
private theorem terminal_packet_bounds_continuous_on_points
    {n : ℕ} {U : Set (PParabolic.Space n × ℝ)} {T K θ σ R ω : ℝ} {p : PParabolic.Exponent}
    (Y : Set (PParabolic.Space n)) (u : PParabolic.Space n × ℝ → ℝ)
    (lo hi : Y→ℕ→ℝ) (v : U→ℝ) (hv : Continuous v)
    (hUae : ∀ᵐ z ∂volume.restrict U,
      ∀ hz : z∈U, v ⟨z,hz⟩=u z)
    (hbounds : ∀ y j, ∀ᵐ z ∂volume.restrict
      (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y.1 (8*(σ^j*R)) ×ˢ
        Ioo (T-K*(θ^j*ω)^(2-p.val)*(σ^j*R)^p.val) T),
      lo y j≤u z ∧ u z≤hi y j)
    (hscope : ∀ (y : Y) (j : ℕ), PParabolic.Regularity.LocalEnergy.Hot.spatialBall y.1 (8*(σ^j*R)) ×ˢ
      Ioo (T-K*(θ^j*ω)^(2-p.val)*(σ^j*R)^p.val) T ⊆ U) :
    ∀ (y : Y) (j : ℕ) (z : PParabolic.Space n×ℝ)
      (hz : z∈PParabolic.Regularity.LocalEnergy.Hot.spatialBall y.1 (8*(σ^j*R)) ×ˢ
        Ioo (T-K*(θ^j*ω)^(2-p.val)*(σ^j*R)^p.val) T),
      lo y j≤v ⟨z,hscope y j hz⟩ ∧ v ⟨z,hscope y j hz⟩≤hi y j := by
  intro y j z hz
  let Q : Set (PParabolic.Space n×ℝ) := PParabolic.Regularity.LocalEnergy.Hot.spatialBall y.1 (8*(σ^j*R)) ×ˢ
    Ioo (T-K*(θ^j*ω)^(2-p.val)*(σ^j*R)^p.val) T
  have hQopen : IsOpen Q := (PParabolic.Regularity.Internal.LocalEnergy.Hot.isOpen_spatialBall _ _).prod isOpen_Ioo
  let μ : Measure Q := volume.comap (Subtype.val : Q → PParabolic.Space n×ℝ)
  have hmap : Measure.map (Subtype.val : Q → PParabolic.Space n×ℝ) μ = volume.restrict Q :=
    map_comap_subtype_coe hQopen.measurableSet volume
  let vQ : Q→ℝ := fun q => v ⟨q.1,hscope y j q.2⟩
  have hvQ : Continuous vQ := by
    apply hv.comp
    exact continuous_subtype_val.subtype_mk _
  let : μ.IsOpenPosMeasure :=
    Measure.IsOpenPosMeasure.comap volume hQopen.isOpenEmbedding_subtypeVal
  have hboundMap : ∀ᵐ x ∂Measure.map (Subtype.val : Q→PParabolic.Space n×ℝ) μ,
      lo y j≤u x ∧ u x≤hi y j := by
    rw [hmap]
    simpa [Q] using hbounds y j
  have hboundQ : ∀ᵐ q ∂μ, lo y j≤u q.1 ∧ u q.1≤hi y j :=
    (MeasurableEmbedding.subtype_coe hQopen.measurableSet).ae_map_iff.mp hboundMap
  have hEqAmbient : ∀ᵐ x ∂volume.restrict Q,
      ∀ hx : x∈U, v ⟨x,hx⟩=u x := by
    exact ae_mono
      (Measure.restrict_mono (hscope y j) le_rfl) hUae
  have hEqQ : ∀ᵐ q ∂μ, vQ q=u q.1 := by
    have hEqAmbientMap : ∀ᵐ x ∂Measure.map (Subtype.val : Q→PParabolic.Space n×ℝ) μ,
        ∀ hx : x∈U, v ⟨x,hx⟩=u x := by
      rw [hmap]
      exact hEqAmbient
    have hEq := (MeasurableEmbedding.subtype_coe hQopen.measurableSet).ae_map_iff.mp hEqAmbientMap
    filter_upwards [hEq] with q hq
    exact hq (hscope y j q.2)
  have hupperAE : ∀ᵐ q ∂μ, vQ q≤hi y j := by
    filter_upwards [hEqQ,hboundQ] with q heq hb
    rw [heq]
    exact hb.2
  have hlowerAE : ∀ᵐ q ∂μ, -vQ q≤-lo y j := by
    filter_upwards [hEqQ,hboundQ] with q heq hb
    rw [heq]
    linarith [hb.1]
  have hupper : ∀ q : Q, vQ q≤hi y j := by
    intro q
    exact PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.le_on_open_of_ae
      (μ:=μ) isOpen_univ (continuousOn_univ.mpr hvQ)
      (by simpa only [Measure.restrict_univ] using hupperAE) q (Set.mem_univ q)
  have hlower : ∀ q : Q, lo y j≤vQ q := by
    intro q
    have hlowerAEcomp : ∀ᵐ q ∂μ,
        ((fun a : ℝ => -a) ∘ vQ) q≤-lo y j := by
      filter_upwards [hlowerAE] with q hq
      simpa only [Function.comp_apply] using hq
    have h := PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.le_on_open_of_ae
      (μ:=μ) isOpen_univ (continuousOn_univ.mpr (continuous_neg.comp hvQ))
      (by simpa only [Measure.restrict_univ] using hlowerAEcomp) q (Set.mem_univ q)
    change -vQ q≤-lo y j at h
    linarith
  let q : Q := ⟨z,hz⟩
  exact ⟨hlower q, hupper q⟩

end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak

/-- Uniform shrinking interval bounds for the same value almost everywhere on fixed-top cylinders
give continuity in the spatial center of the terminal value lying in every interval. -/
private theorem continuous_uniform_terminal_packet_limit
    {n : ℕ} (p : PParabolic.Exponent) (T K θ σ R ω : ℝ)
    (hK : 0<K) (hθ : θ∈Ioo 0 1) (hσ : 0<σ) (hR : 0<R) (hω : 0<ω)
    (Y : Set (PParabolic.Space n)) (u : PParabolic.Space n × ℝ → ℝ)
    (lo hi : Y→ℕ→ℝ) (c : Y→ℝ)
    (hwidth : ∀ y j, hi y j-lo y j=θ^j*ω)
    (hbounds : ∀ y j, ∀ᵐ z ∂volume.restrict
      (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y.1 (8*(σ^j*R)) ×ˢ
        Ioo (T-K*(θ^j*ω)^(2-p.val)*(σ^j*R)^p.val) T),
      lo y j≤u z ∧ u z≤hi y j)
    (hcmem : ∀ y j, lo y j≤c y ∧ c y≤hi y j) :
    Continuous c := by
  apply continuous_iff_continuousAt.mpr
  intro y
  exact continuousAt_terminal_packet_limit p T K θ σ R ω hK hθ hσ hR hω
    Y y.1 y.2 u lo hi c hwidth hbounds hcmem

end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak

/-- The uniform terminal neighborhoods remain inside the original ball. -/
private theorem uniform_terminal_packet_centers_in_domain
    {n : ℕ} (p : PParabolic.Exponent) (b T K θ σ R ω : ℝ)
    (hK : 0<K) (hR : 0<R) (hω : 0<ω)
    (Y D : Set (PParabolic.Space n))
    (hscope : ∀ (y : Y) (j : ℕ), PParabolic.Regularity.LocalEnergy.Hot.spatialBall y.1 (8*(σ^j*R))×ˢ
      Ioo (T-K*(θ^j*ω)^(2-p.val)*(σ^j*R)^p.val) T ⊆ D×ˢIoo b T)
    (hbase : b<T-K*ω^(2-p.val)*R^p.val) : Y⊆D := by
  intro y hy
  have hH : 0<K*ω^(2-p.val)*R^p.val := by
    exact mul_pos (mul_pos hK (Real.rpow_pos_of_pos hω _))
      (Real.rpow_pos_of_pos hR _)
  have hspace : PParabolic.spatialLength (y-y)<8*(σ^0*R) := by
    simp [PParabolic.Analysis.spatialLength_eq_norm]
    positivity
  have heq : K*(θ^0*ω)^(2-p.val)*(σ^0*R)^p.val=
      K*ω^(2-p.val)*R^p.val := by
    simp [pow_zero]
  have htime : T-K*(θ^0*ω)^(2-p.val)*(σ^0*R)^p.val/2 ∈ Ioo b T := by
    rw [heq]
    constructor <;> nlinarith [hbase,hH]
  have hz : (y,T-K*(θ^0*ω)^(2-p.val)*(σ^0*R)^p.val/2) ∈
      PParabolic.Regularity.LocalEnergy.Hot.spatialBall y (8*(σ^0*R))×ˢ
        Ioo (T-K*(θ^0*ω)^(2-p.val)*(σ^0*R)^p.val) T :=
    ⟨hspace,⟨by linarith [hH],by linarith [hH]⟩⟩
  exact (hscope ⟨y,hy⟩ 0 hz).1

end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak

/-- Original bounded forced energy data give a uniform terminal
neighborhood, a continuous interior representative, and the continuous
terminal-value extension estimate at a prescribed point. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_uniform_terminal_packet_extension_on_original_data
    {n : ℕ} (hn : 2≤n) (p : PParabolic.Exponent) (hp : 2<p.val)
    (R0 b T F M : ℝ) (hR0 : 0<R0) (hbT : b<T)
    (hF : 0≤F) (hM : 0≤M)
    (u f : PParabolic.Space n×ℝ→ℝ) (G : PParabolic.Space n×ℝ→PParabolic.HilbertVec n)
    (hEnergy : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall R0) b T u G)
    (hfmeas : AEStronglyMeasurable f
      (volume.restrict (PParabolic.euclideanBall R0×ˢIoo b T)))
    (hfBound : ∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall R0×ˢIoo b T), |f z|≤F)
    (heq : ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.euclideanBall R0×ˢIoo b T),
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val) (volume.restrict (PParabolic.euclideanBall R0×ˢIoo b T)) ∧
      Integrable (fun z=>f z*φ.val z) (volume.restrict (PParabolic.euclideanBall R0×ˢIoo b T)) ∧
      (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z ∂volume.restrict (PParabolic.euclideanBall R0×ˢIoo b T))=
        ∫ z, f z*φ.val z ∂volume.restrict (PParabolic.euclideanBall R0×ˢIoo b T))
    (huBound : ∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall R0×ˢIoo b T), |u z|≤M)
    (x0 : PParabolic.Space n) (hx0 : x0∈PParabolic.euclideanBall R0) :
    ∃ (Y : Set (PParabolic.Space n)) (_hYopen : IsOpen Y) (_hY : x0∈Y)
      (K cf θ ε σ R ω : ℝ) (lo hi : Y→ℕ→ℝ) (c : Y→ℝ)
      (v : (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R0) b T)→ℝ),
      1<K ∧ 0<cf ∧ θ∈Ioo 0 1 ∧ ε∈Ioo 0 1 ∧ θ=1-ε/2 ∧
      0<σ ∧ 8*σ<1 ∧ K*θ^(2-p.val)*σ^p.val≤1 ∧ σ^p.val≤θ^(p.val-1) ∧
      0<R ∧ 0<ω ∧ F*R^p.val≤cf*ω^(p.val-1) ∧ 2*M≤ω ∧
      b<T-K*ω^(2-p.val)*R^p.val ∧
      Continuous v ∧
      (∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R0) b T),
        ∀ hz, v ⟨z,hz⟩=u z) ∧
      (∀ y j, hi y j-lo y j=θ^j*ω) ∧
      (∀ y j, ∀ᵐ z ∂volume.restrict
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y.1 (8*(σ^j*R))×ˢ
          Ioo (T-K*(θ^j*ω)^(2-p.val)*(σ^j*R)^p.val) T),
        lo y j≤u z ∧ u z≤hi y j) ∧
      (∀ y j, lo y j≤c y ∧ c y≤hi y j) ∧
      (∀ (y : Y) (j : ℕ), PParabolic.Regularity.LocalEnergy.Hot.spatialBall y.1 (8*(σ^j*R))×ˢ
        Ioo (T-K*(θ^j*ω)^(2-p.val)*(σ^j*R)^p.val) T ⊆
          PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R0) b T) ∧
      (∀ y : Y, y.1∈PParabolic.euclideanBall R0) ∧
      Continuous c ∧
      (∀ (y : Y) (j : ℕ) (z : PParabolic.Space n×ℝ),
        z∈PParabolic.Regularity.LocalEnergy.Hot.spatialBall y.1 (8*(σ^j*R))×ˢ
        Ioo (T-K*(θ^j*ω)^(2-p.val)*(σ^j*R)^p.val) T →
        ∃ hzU : z∈PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R0) b T,
          lo y j≤v ⟨z,hzU⟩ ∧ v ⟨z,hzU⟩≤hi y j) ∧
      (∀ (y : Y) (δ : ℝ), 0<δ → ∃ r H : ℝ, 0<r ∧ 0<H ∧
        ∀ z : PParabolic.Space n×ℝ, PParabolic.spatialLength (z.1-y.1)<r → T-H<z.2 → z.2<T →
          ∃ hz : z∈PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R0) b T,
            |v ⟨z,hz⟩-c y|<δ) := by
  obtain ⟨K,cf,θ,ε,σ,R,ω,hK,hcf,hθ,hε,hθeq,hσ,h8σ,hscale,hforceScale,
      hR,hω,hforce,hamp,hbottom,Y,_hYopen,_hY,lo,hi,c,hwidth,hbounds,hcmem,hscope⟩ :=
    Wiener.LocalEnergy.Weak.exists_uniform_degenerate_terminal_packets_on_original_data hn p hp R0 b T F M
      hR0 hbT hF hM u f G hEnergy hfmeas hfBound heq huBound x0 hx0
  let U : Set (PParabolic.Space n×ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R0) b T
  obtain ⟨v,hv,hUae⟩ := PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_degenerate_interior_continuous_representative
    hn p hp R0 b T F M hR0 hbT hF hM u f G (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.toLocalEnergy (h := hEnergy)) hfmeas hfBound heq huBound
  have hscopeU : ∀ (y : Y) (j : ℕ),
      PParabolic.Regularity.LocalEnergy.Hot.spatialBall y.1 (8*(σ^j*R))×ˢ
        Ioo (T-K*(θ^j*ω)^(2-p.val)*(σ^j*R)^p.val) T ⊆ U := by
    simpa [U, PParabolic.spaceTimeCylinder] using hscope
  have hboundsV := Wiener.LocalEnergy.Weak.terminal_packet_bounds_continuous_on_points Y u lo hi v hv hUae
    hbounds hscopeU
  have hc : Continuous c := Wiener.LocalEnergy.Weak.continuous_uniform_terminal_packet_limit p T K θ σ R ω
    (by linarith [hK]) hθ hσ hR hω Y u lo hi c hwidth hbounds hcmem
  have hscopeReal : ∀ (y : Y) (j : ℕ),
      PParabolic.Regularity.LocalEnergy.Hot.spatialBall y.1 (8*(σ^j*R))×ˢ
        Ioo (T-K*(θ^j*ω)^(2-p.val)*(σ^j*R)^p.val) T ⊆
          PParabolic.euclideanBall R0×ˢIoo b T := by
    simpa [U, PParabolic.spaceTimeCylinder] using hscopeU
  have hYsub : Y⊆PParabolic.euclideanBall R0 :=
    Wiener.LocalEnergy.Weak.uniform_terminal_packet_centers_in_domain p b T K θ σ R ω
      (by linarith [hK]) hR hω Y (PParabolic.euclideanBall R0) hscopeReal hbottom
  have hYdomain : ∀ y : Y, y.1∈PParabolic.euclideanBall R0 := fun y => hYsub y.2
  have happroach (y : Y) (δ : ℝ) (hδ : 0<δ) :=
    Wiener.LocalEnergy.Weak.terminal_packet_limit_controls_interior_approach p T K θ σ R ω
      (by linarith [hK]) hθ hσ hR hω Y y.1 y.2 lo hi c hwidth hcmem U v hscopeU
      hboundsV δ hδ
  refine ⟨Y,_hYopen,_hY,K,cf,θ,ε,σ,R,ω,lo,hi,c,v,hK,hcf,hθ,hε,hθeq,
    hσ,h8σ,hscale,hforceScale,hR,hω,hforce,hamp,hbottom,hv,hUae,hwidth,
    hbounds,hcmem,hscopeU,hYdomain,hc,?_,?_⟩
  · intro y j z hz
    exact ⟨hscopeU y j hz,hboundsV y j z hz⟩
  · intro y δ hδ
    exact happroach y δ hδ

end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak

/-- The interval limit glued to the continuous interior representative is
continuous at every point of the terminal face of a local closed cylinder. -/
private theorem continuousAt_terminal_packet_extension
    {n : ℕ} {Y D : Set (PParabolic.Space n)} {a b T : ℝ}
    (hab : b<a) (haT : a<T) (hYD : Y⊆D)
    (v : (D×ˢIoo b T)→ℝ) (c : Y→ℝ) (hc : Continuous c)
    (happroach : ∀ (y : Y) (ε : ℝ), 0<ε →
      ∃ r H : ℝ, 0<r ∧ 0<H ∧
        ∀ z : PParabolic.Space n×ℝ, PParabolic.spatialLength (z.1-y.1)<r → T-H<z.2 → z.2<T →
          ∃ hz : z∈D×ˢIoo b T, |v ⟨z,hz⟩-c y|<ε) :
    let S : Set (PParabolic.Space n×ℝ) := Y×ˢIcc a T
    let W : S→ℝ := fun q =>
      if ht : q.1.2<T then
        v ⟨q.1, ⟨hYD q.2.1, ⟨lt_of_lt_of_le hab q.2.2.1,ht⟩⟩⟩
      else c ⟨q.1.1,q.2.1⟩
    ∀ y : Y, ContinuousAt W ⟨(y.1,T),⟨y.2,⟨haT.le,le_rfl⟩⟩⟩ := by
  let S : Set (PParabolic.Space n×ℝ) := Y×ˢIcc a T
  let W : S→ℝ := fun q =>
    if ht : q.1.2<T then
      v ⟨q.1,⟨hYD q.2.1,⟨lt_of_lt_of_le hab q.2.2.1,ht⟩⟩⟩
    else c ⟨q.1.1,q.2.1⟩
  change ∀ y : Y, ContinuousAt W ⟨(y.1,T),⟨y.2,⟨haT.le,le_rfl⟩⟩⟩
  intro y
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨r,H,hr,hH,hnear⟩ := happroach y ε hε
  let z₀ : S := ⟨(y.1,T),⟨y.2,⟨haT.le,le_rfl⟩⟩⟩
  let π : S→Y := fun q => ⟨q.1.1,q.2.1⟩
  have hπ : Continuous π := by
    exact (continuous_fst.comp continuous_subtype_val).subtype_mk _
  have hspatialLength : Continuous (PParabolic.spatialLength : PParabolic.Space n→ℝ) := by
    have hnorm : Continuous (fun x : PParabolic.Space n => ‖PParabolic.HilbertVec.ofVec x‖) := by
      simpa only [PParabolic.HilbertVec.ofVecL_apply] using (PParabolic.HilbertVec.ofVecL n).continuous.norm
    exact hnorm.congr (fun x => (PParabolic.Analysis.spatialLength_eq_norm x).symm)
  have hcoords : Continuous (fun q : S => q.1.1-y.1) := by
    exact (continuous_fst.comp continuous_subtype_val).sub
      (continuous_const : Continuous fun _ : S => y.1)
  have hlen : Continuous (fun q : S => PParabolic.spatialLength (q.1.1-y.1)) :=
    hspatialLength.comp hcoords
  have htime : Continuous (fun q : S => q.1.2) :=
    continuous_snd.comp continuous_subtype_val
  have hlenNear : ∀ᶠ q in 𝓝 z₀, PParabolic.spatialLength (q.1.1-y.1)<r := by
    have ht := (hlen.continuousAt (x:=z₀)).tendsto
    have hzero : PParabolic.spatialLength (z₀.1.1-y.1)=0 := by simp [z₀,PParabolic.Analysis.spatialLength_eq_norm]
    rw [hzero] at ht
    exact ht.eventually (Iio_mem_nhds hr)
  have htimeNear : ∀ᶠ q in 𝓝 z₀, T-H<q.1.2 := by
    have ht := (htime.continuousAt (x:=z₀)).tendsto
    exact ht.eventually (Ioi_mem_nhds (by linarith))
  have hcNear : ∀ᶠ q in 𝓝 z₀, |c (π q)-c y|<ε := by
    have ht := (hc.continuousAt (x:=y)).tendsto.comp
      (hπ.continuousAt (x:=z₀)).tendsto
    exact ht.eventually (Metric.ball_mem_nhds _ hε)
  have hfinal : ∀ᶠ q in 𝓝 z₀, dist (W q) (W z₀)<ε := by
    filter_upwards [hlenNear,htimeNear,hcNear] with q hqLen hqTime hqC
    by_cases htq : q.1.2<T
    · obtain ⟨_hz,hclose⟩ := hnear q.1 hqLen hqTime htq
      have hWq : W q=v ⟨q.1,⟨hYD q.2.1,⟨lt_of_lt_of_le hab q.2.2.1,htq⟩⟩⟩ := by
        simp [W,htq]
      have hWz : W z₀=c y := by simp [W,z₀]
      rw [hWq,hWz,Real.dist_eq]
      exact hclose
    · have hqle : q.1.2≤T := q.2.2.2
      have hqt : q.1.2=T := le_antisymm hqle (le_of_not_gt htq)
      have hWq : W q=c (π q) := by simp [W,htq,π]
      have hWz : W z₀=c y := by simp [W,z₀]
      rw [hWq,hWz,Real.dist_eq]
      exact hqC
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp hfinal
  exact ⟨δ,hδ,fun q hq => hsub hq⟩

end Wiener.LocalEnergy.Weak


namespace Wiener.LocalEnergy.Weak

/-- The scalar extension is continuous on the full local closed cylinder:
ordinary interior continuity comes from the regular representative and every
terminal point uses the limit of the fixed-top interval bounds. -/
private theorem continuous_terminal_packet_extension
    {n : ℕ} {Y D : Set (PParabolic.Space n)} {a b T : ℝ}
    (hab : b<a) (haT : a<T) (hYD : Y⊆D)
    (v : (D×ˢIoo b T)→ℝ) (hv : Continuous v)
    (c : Y→ℝ) (hc : Continuous c)
    (happroach : ∀ (y : Y) (ε : ℝ), 0<ε →
      ∃ r H : ℝ, 0<r ∧ 0<H ∧
        ∀ z : PParabolic.Space n×ℝ, PParabolic.spatialLength (z.1-y.1)<r → T-H<z.2 → z.2<T →
          ∃ hz : z∈D×ˢIoo b T, |v ⟨z,hz⟩-c y|<ε) :
    let S : Set (PParabolic.Space n×ℝ) := Y×ˢIcc a T
    let W : S→ℝ := fun q =>
      if ht : q.1.2<T then
        v ⟨q.1,⟨hYD q.2.1,⟨lt_of_lt_of_le hab q.2.2.1,ht⟩⟩⟩
      else c ⟨q.1.1,q.2.1⟩
    Continuous W := by
  let S : Set (PParabolic.Space n×ℝ) := Y×ˢIcc a T
  let W : S→ℝ := fun q =>
    if ht : q.1.2<T then
      v ⟨q.1,⟨hYD q.2.1,⟨lt_of_lt_of_le hab q.2.2.1,ht⟩⟩⟩
    else c ⟨q.1.1,q.2.1⟩
  change Continuous W
  let O : Set S := {q | q.1.2<T}
  have hOopen : IsOpen O := isOpen_Iio.preimage (continuous_snd.comp continuous_subtype_val)
  let g : O→(D×ˢIoo b T) := fun q =>
    ⟨q.1.1,⟨hYD q.1.2.1,⟨lt_of_lt_of_le hab q.1.2.2.1,q.2⟩⟩⟩
  have hg : Continuous g := by
    apply (continuous_subtype_val.comp continuous_subtype_val).subtype_mk
  have hWcontO : ContinuousOn W O := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hEq : (fun q : O => W q.1)=fun q=>v (g q) := by
      funext q
      have hqt : q.1.1.2<T := q.2
      simp [W,g,hqt]
    change Continuous (fun q : O => W q.1)
    rw [hEq]
    exact hv.comp hg
  have hterm := continuousAt_terminal_packet_extension hab haT hYD v c hc happroach
  apply continuous_iff_continuousAt.mpr
  intro q
  by_cases ht : q.1.2<T
  · have hqO : q∈O := ht
    exact hOopen.continuousOn_iff.mp hWcontO hqO
  · have hqt : q.1.2=T := le_antisymm q.2.2.2 (le_of_not_gt ht)
    let y : Y := ⟨q.1.1,q.2.1⟩
    let q₀ : S := ⟨(y.1,T),⟨y.2,⟨haT.le,le_rfl⟩⟩⟩
    have hqeq : q=q₀ := by
      apply Subtype.ext
      apply Prod.ext <;> simp [q₀,y,hqt]
    rw [hqeq]
    exact hterm y

end Wiener.LocalEnergy.Weak


namespace Wiener.LocalEnergy.Weak
open Wiener.Evolution

/-- The fixed-top terminal construction on original bounded forced data gives
a pointwise continuous extension, its DCT L2 path, and every-time agreement
with the original energy path after localizing space and time. -/
private theorem exists_terminal_slice_extension_and_original_path_on_original_data
    {n : ℕ} (hn : 2≤n) (p : PParabolic.Exponent) (hp : 2<p.val)
    (R0 b T F M : ℝ) (hR0 : 0<R0) (hbT : b<T)
    (hF : 0≤F) (hM : 0≤M)
    (u f : PParabolic.Space n×ℝ→ℝ) (G : PParabolic.Space n×ℝ→PParabolic.HilbertVec n)
    (hEnergy : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall R0) b T u G)
    (hfmeas : AEStronglyMeasurable f
      (volume.restrict (PParabolic.euclideanBall R0×ˢIoo b T)))
    (hfBound : ∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall R0×ˢIoo b T), |f z|≤F)
    (heq : ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.euclideanBall R0×ˢIoo b T),
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val)
          (volume.restrict (PParabolic.euclideanBall R0×ˢIoo b T)) ∧
      Integrable (fun z=>f z*φ.val z)
          (volume.restrict (PParabolic.euclideanBall R0×ˢIoo b T)) ∧
      (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z ∂volume.restrict
          (PParabolic.euclideanBall R0×ˢIoo b T))=
        ∫ z, f z*φ.val z ∂volume.restrict (PParabolic.euclideanBall R0×ˢIoo b T))
    (huBound : ∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall R0×ˢIoo b T), |u z|≤M)
    (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R0) b T)
    (hPraw : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (P.interior t : PParabolic.Space n→ℝ)=ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R0)]
        fun x=>u (x,t.val))
    (x0 : PParabolic.Space n) (hx0 : x0∈PParabolic.euclideanBall R0) :
    ∃ (Y : Set (PParabolic.Space n)), IsOpen Y ∧ x0∈Y ∧
    ∃ (hYD : Y⊆PParabolic.euclideanBall R0), ∃ (a : ℝ) (hab : b<a), a<T ∧
    ∃ (W : (Y×ˢIcc a T)→ℝ), Continuous W ∧
      (∀ q, |W q|≤M) ∧
    ∃ L : PParabolic.FunctionSpaces.Evolution.HPath Y a T,
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a T,
        (fun x : Y => (L t : PParabolic.Space n→ℝ) x.1) =ᵐ[volume.comap (Subtype.val : Y→PParabolic.Space n)]
          fun x=>W ⟨(x.1,t.val),⟨x.2,t.property⟩⟩) ∧
      L=PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath hYD
        (PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath P (le_of_lt hab) le_rfl) := by
  obtain ⟨Y,hYopen,hY,K,cf,θ,ε,σ,R,ω,lo,hi,c',v,hK,hcf,hθ,hε,hθeq,
      hσ,h8σ,hscale,hforceScale,hR,hω,hforce,hamp,hbottom,hv,hUae,hwidth,
      hbounds,hcmem,hscope,hYdomain,hc,hboundsV,happroach⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_uniform_terminal_packet_extension_on_original_data hn p hp R0 b T F M
      hR0 hbT hF hM u f G hEnergy hfmeas hfBound heq huBound x0 hx0
  let U : Set (PParabolic.Space n×ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R0) b T
  have hUopen : IsOpen U := by
    simpa [U,PParabolic.spaceTimeCylinder] using (PParabolic.Analysis.isOpen_euclideanBall R0).prod isOpen_Ioo
  have hvBound := continuous_open_representative_abs_bound hUopen u M v hv hUae huBound
  have hYD : Y⊆PParabolic.euclideanBall R0 := fun x hx => hYdomain ⟨x,hx⟩
  have hH0 : 0<K*ω^(2-p.val)*R^p.val := by
    exact mul_pos (mul_pos (by linarith [hK])
      (Real.rpow_pos_of_pos hω (2-p.val))) (Real.rpow_pos_of_pos hR p.val)
  let a : ℝ := (b+(T-K*ω^(2-p.val)*R^p.val))/2
  have hab : b<a := by dsimp [a]; linarith [hbottom]
  have haT : a<T := by dsimp [a]; linarith [hbottom,hH0]
  have haH : a<T-K*ω^(2-p.val)*R^p.val := by dsimp [a]; linarith [hbottom]
  have hYbounded : Bornology.IsBounded Y := (PParabolic.Analysis.isBounded_euclideanBall R0).subset hYD
  let S : Set (PParabolic.Space n×ℝ) := Y×ˢIcc a T
  let W : S→ℝ := fun q =>
    if ht : q.1.2<T then
      v ⟨q.1,⟨hYD q.2.1,⟨lt_of_lt_of_le hab q.2.2.1,ht⟩⟩⟩
    else c' ⟨q.1.1,q.2.1⟩
  have hW : Continuous W := by
    exact continuous_terminal_packet_extension hab haT hYD v hv c' hc happroach
  have hcBound (y : Y) : |c' y|≤M := by
    by_contra hnot
    have hgt : M < |c' y| := lt_of_not_ge hnot
    let δ : ℝ := (|c' y|-M)/2
    have hδ : 0<δ := by dsimp [δ]; linarith
    obtain ⟨r,H,hr,hHnear,hnear⟩ := happroach y δ hδ
    let s : ℝ := min (H/2) ((T-a)/2)
    have hs : 0<s := by
      dsimp [s]
      exact lt_min (by positivity) (by linarith)
    have hsH : s<H := by dsimp [s]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hsT : s<T-a := by dsimp [s]; exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    let z : PParabolic.Space n×ℝ := (y.1,T-s)
    have hzspace : PParabolic.spatialLength (z.1-y.1)<r := by simp [z,PParabolic.Analysis.spatialLength_eq_norm]; exact hr
    have hztop : z.2<T := by dsimp [z]; linarith
    have hzbottom : T-H<z.2 := by dsimp [z]; linarith
    obtain ⟨hzU,hclose⟩ := hnear z hzspace hzbottom hztop
    have hval := hvBound z hzU
    have htri : |c' y|≤|c' y-v ⟨z,hzU⟩|+|v ⟨z,hzU⟩| := by
      calc
        |c' y|=|(c' y-v ⟨z,hzU⟩)+v ⟨z,hzU⟩| := by congr 1; ring
        _≤|c' y-v ⟨z,hzU⟩|+|v ⟨z,hzU⟩| := abs_add_le _ _
    have hclose' : |c' y-v ⟨z,hzU⟩|<δ := by
      simpa only [abs_sub_comm] using hclose
    have hδval : δ=(|c' y|-M)/2 := rfl
    nlinarith [htri,hval,hclose',hgt,hδval]
  have hWbound : ∀ q : S, |W q|≤M := by
    intro q
    by_cases ht : q.1.2<T
    · simp only [W, dif_pos ht]
      exact hvBound q.1 ⟨hYD q.2.1,⟨lt_of_lt_of_le hab q.2.2.1,ht⟩⟩
    · have hqt : q.1.2=T := le_antisymm q.2.2.2 (le_of_not_gt ht)
      simp only [W, dif_neg ht]
      exact hcBound ⟨q.1.1,q.2.1⟩
  obtain ⟨L,hLslice⟩ := continuous_bounded_terminal_cylinder_has_HPath
    hYopen hYbounded haT W hW M hM hWbound
  let Pbase : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R0) a T :=
    PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath P (le_of_lt hab) le_rfl
  have hPbaseRaw : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a T,
      (Pbase.interior t : PParabolic.Space n→ℝ)=ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R0)]
        fun x=>u (x,t.val) := by
    have hinc := (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.quasiMeasurePreserving_timeWindowInclusion
      (le_of_lt hab) le_rfl).ae hPraw
    filter_upwards [hinc] with t ht
    simpa [Pbase,PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath,PParabolic.Equation.LocalEnergy.Weak.Trace.timeWindowInclusion,
      PParabolic.Equation.LocalEnergy.Weak.Trace.closedWindowInclusion,PParabolic.FunctionSpaces.Evolution.HPath.interior,PParabolic.FunctionSpaces.Evolution.Time.toClosed] using ht
  have hPrawA := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath_raw hYD Pbase hPbaseRaw
  let P0 : PParabolic.FunctionSpaces.Evolution.HPath Y a T := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath hYD Pbase
  let νY : Measure Y := volume.comap (Subtype.val : Y→PParabolic.Space n)
  have hmpY : MeasurePreserving (Subtype.val : Y→PParabolic.Space n) νY (PParabolic.FunctionSpaces.spatialMeasure Y) := by
    refine ⟨measurable_subtype_coe,?_⟩
    dsimp [νY,PParabolic.FunctionSpaces.spatialMeasure]
    exact map_comap_subtype_coe hYopen.measurableSet volume
  have hVsections := ae_restricted_cylinder_sections (PParabolic.euclideanBall R0) b T
    (fun z => ∀ hz : z∈U, v ⟨z,hz⟩=u z) hUae
  have hVsectionsA : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure Y,
        ∀ hz : (x,t.val)∈U, v ⟨(x,t.val),hz⟩=u (x,t.val) := by
    have htime := (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.quasiMeasurePreserving_timeWindowInclusion
      (le_of_lt hab) le_rfl).ae hVsections
    filter_upwards [htime] with t ht
    filter_upwards [ae_mono (Measure.restrict_mono hYD le_rfl) (ht)] with x hx
    simpa [PParabolic.Equation.LocalEnergy.Weak.Trace.timeWindowInclusion] using hx
  have hLraw : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a T,
      (L.interior t : PParabolic.Space n→ℝ)=ᵐ[PParabolic.FunctionSpaces.spatialMeasure Y] fun x=>u (x,t.val) := by
    filter_upwards [hVsectionsA] with t ht
    have hLsub : ∀ᵐ x ∂νY,
        (L.interior t : PParabolic.Space n→ℝ) x.1=u (x.1,t.val) := by
      have hLx := hLslice (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
      have hVx := hmpY.quasiMeasurePreserving.ae ht
      filter_upwards [hLx,hVx] with x hxL hxV
      have hzU : (x.1,t.val)∈U := by
        change (x.1,t.val)∈PParabolic.euclideanBall R0×ˢIoo b T
        exact ⟨hYD x.2,⟨lt_trans hab t.property.1,t.property.2⟩⟩
      have htime : t.val<T := t.property.2
      change (L (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) : PParabolic.Space n→ℝ) x.1 = u (x.1,t.val)
      have hxLW : (L (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) : PParabolic.Space n→ℝ) x.1 =
          W ⟨(x.1,t.val),⟨x.2,⟨t.property.1.le,t.property.2.le⟩⟩⟩ := by
        simpa only [PParabolic.FunctionSpaces.Evolution.Time.Internal.toClosed_val] using hxL
      rw [hxLW]
      have hWv : W ⟨(x.1,t.val),⟨x.2,⟨t.property.1.le,t.property.2.le⟩⟩⟩=
          v ⟨(x.1,t.val),hzU⟩ := by simp [W,htime]
      rw [hWv]
      exact hxV hzU
    have hLmap : ∀ᵐ x ∂Measure.map (Subtype.val : Y→PParabolic.Space n) νY,
        (L.interior t : PParabolic.Space n→ℝ) x=u (x,t.val) :=
      (MeasurableEmbedding.subtype_coe hYopen.measurableSet).ae_map_iff.mpr hLsub
    rw [hmpY.map_eq] at hLmap
    exact hLmap
  have hpaths : P0=L := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.paths_eq_of_raw (R:=u) haT P0 L hPrawA hLraw
  refine ⟨Y,hYopen,hY,hYD,a,hab,haT,W,hW,hWbound,L,hLslice,?_⟩
  simpa [P0,Pbase] using hpaths.symm

end Wiener.LocalEnergy.Weak
