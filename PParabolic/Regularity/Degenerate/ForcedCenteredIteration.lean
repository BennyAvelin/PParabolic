/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ForcedOscillationConstruction
public import PParabolic.Regularity.Degenerate.ForcedOscillationFixedTop
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Weak

/-- The three source scale conditions have a simultaneous choice. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_degenerate_forced_iteration_scales {p θ K : ℝ}
    (hp : 2 < p) (hθ : 0 < θ) (hθ1 : θ < 1) (hK : 1 < K) :
    ∃ σ q : ℝ, 0 < σ ∧ 8*σ < 1 ∧
      K*θ^(2-p)*σ^p ≤ 1 ∧ σ^p ≤ θ^(p-1) ∧
      q = p+(2-p)*Real.log θ/Real.log σ ∧ 1 < q := by
  let a : ℝ := (p-1)/p
  let A : ℝ := 8*(K+1)
  let σ : ℝ := θ^a/A
  let q : ℝ := p+(2-p)*Real.log θ/Real.log σ
  have hp0 : 0 < p := by linarith
  have ha : 0 < a := by dsimp [a]; exact div_pos (by linarith) hp0
  have hA : 1 < A := by dsimp [A]; nlinarith
  have hK1 : 1 < K+1 := by linarith
  have hKpos : 0 < K := by linarith
  have hApos : 0 < A := by linarith
  have hθa : θ^a < 1 := Real.rpow_lt_one hθ.le hθ1 ha
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have h8σ : 8*σ < 1 := by
    have hformula : 8*σ = θ^a/(K+1) := by
      dsimp [σ,A]
      field_simp [ne_of_gt (by linarith : 0 < K+1)]
    rw [hformula]
    apply (div_lt_one (by linarith : 0 < K+1)).2
    exact lt_trans hθa hK1
  have hsigpow : σ^p = θ^(p-1)/A^p := by
    dsimp [σ]
    rw [Real.div_rpow (Real.rpow_nonneg hθ.le a) hApos.le,
      ← Real.rpow_mul hθ.le]
    have hap : a*p = p-1 := by dsimp [a]; field_simp [hp0.ne']
    rw [hap]
  have hthetaexp : 0 < θ^(p-1) := Real.rpow_pos_of_pos hθ _
  have hApow1 : 1 < A^p := Real.one_lt_rpow hA (by linarith)
  have hsigle : σ^p ≤ θ^(p-1) := by
    rw [hsigpow]
    exact div_le_self hthetaexp.le (by linarith)
  have hAgtK : K < A := by dsimp [A]; nlinarith
  have hAexp : A < A^p := by
    have hpow : (A:ℝ)^p = A * A^(p-1) := by
      calc
        A^p = A^(1+(p-1)) := by congr 1; ring
        _ = A^1*A^(p-1) := Real.rpow_add hApos 1 (p-1)
        _ = A*A^(p-1) := by rw [Real.rpow_one]
    rw [hpow]
    have hmore : 1 < A^(p-1) := Real.one_lt_rpow hA (by linarith)
    nlinarith
  have hKApow : K < A^p := lt_trans hAgtK hAexp
  have hpowprod : θ^(2-p)*θ^(p-1) = θ := by
    rw [← Real.rpow_add hθ]
    have he : (2-p)+(p-1)=1 := by ring
    rw [he, Real.rpow_one]
  have hforce : K*θ^(2-p)*σ^p ≤ 1 := by
    rw [hsigpow]
    have hratio : K/A^p < 1 := (div_lt_one (Real.rpow_pos_of_pos hApos p)).2 hKApow
    have hθ0 : 0 < θ := hθ
    have hnonneg : 0 ≤ K*θ/A^p := by positivity
    have hprod : K*θ/A^p < 1 := by
      calc
        K*θ/A^p < K*1/A^p := by
          apply div_lt_div_of_pos_right _ (Real.rpow_pos_of_pos hApos p)
          exact mul_lt_mul_of_pos_left hθ1 hKpos
        _ = K/A^p := by ring
        _ < 1 := hratio
    calc
      K*θ^(2-p)*(θ^(p-1)/A^p) = K*(θ^(2-p)*θ^(p-1))/A^p := by ring
      _ = K*θ/A^p := by rw [hpowprod]
      _ ≤ 1 := le_of_lt hprod
  have hlogθ : Real.log θ < 0 := Real.log_neg hθ hθ1
  have hlogA : 0 < Real.log A := Real.log_pos hA
  have hlogσ : Real.log σ = a*Real.log θ-Real.log A := by
    dsimp [σ]
    rw [Real.log_div (Real.rpow_pos_of_pos hθ a).ne' hApos.ne',
      Real.log_rpow hθ]
  have hlogσneg : Real.log σ < 0 := by rw [hlogσ]; nlinarith
  have hratio : Real.log θ/Real.log σ < 1/a := by
    let X : ℝ := -Real.log θ
    let Y : ℝ := -Real.log σ
    have hX : 0 < X := by dsimp [X]; linarith
    have hY : 0 < Y := by dsimp [Y]; linarith
    have hXaY : a*X < Y := by
      dsimp [X,Y]
      rw [hlogσ]
      nlinarith [mul_pos ha hlogA]
    have hXlt : X < Y/a := (lt_div_iff₀ ha).2 (by nlinarith)
    have hXY : X/Y < 1/a := by
      apply (div_lt_iff₀ hY).2
      calc
        X < Y/a := hXlt
        _ = (1/a)*Y := by ring
    have hratioeq : Real.log θ/Real.log σ = X/Y := by
      dsimp [X,Y]
      ring
    rw [hratioeq]
    exact hXY
  have hqbound : p/(p-1) < q := by
    dsimp [q]
    have hmul := mul_lt_mul_of_neg_left hratio (show 2-p < 0 by linarith)
    have hsum : p+(2-p)/a=p/(p-1) := by
      dsimp [a]
      field_simp [hp0.ne', (show p-1 ≠ 0 by linarith)]
      ring
    calc
      p/(p-1) = p+(2-p)/a := hsum.symm
      _ = (2-p)*(1/a)+p := by ring
      _ < (2-p)*(Real.log θ/Real.log σ)+p := by simpa only [add_comm] using add_lt_add_right hmul p
      _ = p+(2-p)*Real.log θ/Real.log σ := by ring
  have hpquot : 1 < p/(p-1) := by
    rw [one_lt_div (by linarith : 0 < p-1)]
    linarith
  exact ⟨σ,q,hσ,h8σ,hforce,hsigle,rfl,lt_trans hpquot hqbound⟩


/-- Finite forced oscillation iterations at the source's shifted tops. The
input on the common open cylinder is the original value, flux, and forcing. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_degenerate_forced_centered_oscillation_neighborhoods
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ K cf θ σ : ℝ, 1 < K ∧ 0 < cf ∧ θ ∈ Ioo 0 1 ∧ σ ∈ Ioo 0 (1/4) ∧
      K*θ^(2-p.val)*σ^p.val ≤ 1 ∧ σ^p.val ≤ θ^(p.val-1) ∧
      1 < p.val+(2-p.val)*Real.log θ/Real.log σ ∧
    ∀ (x0 : PParabolic.Space n) (tstar R ω0 F M : ℝ),
      0 < R → 0 < ω0 → 0 ≤ F → 0 ≤ M → 2*M ≤ ω0 →
      F*R^p.val ≤ cf*ω0^(p.val-1) →
      let H0 : ℝ := K*ω0^(2-p.val)*R^p.val
      let D : Set (PParabolic.Space n) := PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R)
      let U : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo (tstar-H0) (tstar+H0/2)
      ∀ (u f : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D (tstar-H0) (tstar+H0/2) u G →
        AEStronglyMeasurable f (volume.restrict U) →
        (∀ᵐ z ∂volume.restrict U, |f z| ≤ F) →
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val) (volume.restrict U) ∧
          Integrable (fun z => f z*φ.val z) (volume.restrict U) ∧
          (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z ∂volume.restrict U) =
            ∫ z, f z*φ.val z ∂volume.restrict U) →
        (∀ᵐ z ∂volume.restrict U, |u z| ≤ M) →
        ∃ lo hi : ℕ → ℝ, ∃ c : ℝ,
          (∀ j, hi j-lo j=θ^j*ω0) ∧
          (∀ j, ∀ᵐ z ∂volume.restrict
            (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*(σ^j*R)) ×ˢ
              Ioo (tstar-(K*(θ^j*ω0)^(2-p.val)*(σ^j*R)^p.val)/2)
                  (tstar+(K*(θ^j*ω0)^(2-p.val)*(σ^j*R)^p.val)/2)),
            lo j ≤ u z ∧ u z ≤ hi j) ∧
          (∀ j k, ∃ a : ℝ, lo j ≤ a ∧ a ≤ hi j ∧ lo k ≤ a ∧ a ≤ hi k) ∧
          CauchySeq (fun j => (lo j+hi j)/2) ∧
          Tendsto (fun j => (lo j+hi j)/2) atTop (𝓝 c) ∧
          (∀ j, lo j ≤ c ∧ c ≤ hi j) ∧
          Tendsto (fun j => σ^j*R) atTop (𝓝 0) ∧
          Tendsto (fun j => K*(θ^j*ω0)^(2-p.val)*(σ^j*R)^p.val)
            atTop (𝓝 0) := by
  obtain ⟨K,cf,θ,hK,hcf,hθ,hstep⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_degenerate_forced_oscillation_constants hn p hp
  obtain ⟨σ,q,hσ,h8σ,hscale,hforceScale,rfl,hqpos⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_degenerate_forced_iteration_scales hp hθ.1 hθ.2 hK
  have hσquarter : σ < 1/4 := by nlinarith
  have hσI : σ ∈ Ioo 0 (1/4) := ⟨hσ,hσquarter⟩
  refine ⟨K,cf,θ,σ,hK,hcf,hθ,hσI,hscale,hforceScale,hqpos,?_⟩
  intro x0 tstar R ω0 F M hR hω0 hF hM hamp hsmall
  dsimp only
  intro u f G hEnergy hfmeas hfBound heq huBound
  let H0 : ℝ := K*ω0^(2-p.val)*R^p.val
  let D : Set (PParabolic.Space n) := PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R)
  let U : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo (tstar-H0) (tstar+H0/2)
  let Rj : ℕ → ℝ := fun j => σ^j*R
  let ωj : ℕ → ℝ := fun j => θ^j*ω0
  let Hj : ℕ → ℝ := fun j => K*(ωj j)^(2-p.val)*(Rj j)^p.val
  let Q : ℕ → ℝ → Set (PParabolic.Space n × ℝ) := fun j e =>
    PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*Rj j) ×ˢ Ioo (e-Hj j) e
  let N : ℕ → Set (PParabolic.Space n × ℝ) := fun j =>
    PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*Rj j) ×ˢ Ioo (tstar-Hj j/2) (tstar+Hj j/2)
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
    exact mul_pos (pow_pos hθpos j) hω0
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
  have hH0pos : 0 < H0 := by dsimp [H0]; positivity
  have hH0eq : Hj 0=H0 := by simp [Hj,Rj,ωj,H0]
  have hHgeom (j : ℕ) : Hj j=H0*ρ^j := by
    induction j with
    | zero => simpa using hH0eq
    | succ j ih => rw [hHrec,ih,pow_succ]; ring
  have hHle (j : ℕ) : Hj j ≤ H0 := by
    rw [hHgeom]
    exact mul_le_of_le_one_right hH0pos.le (pow_le_one₀ hρpos.le hρlt.le)
  have hHpos (j : ℕ) : 0 < Hj j := by
    dsimp [Hj]
    positivity
  have hRle (j : ℕ) : Rj j ≤ R := by
    dsimp [Rj]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (show σ^j ≤ 1 from pow_le_one₀ hσ.le hσlt.le) hR.le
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
  have hDle (j : ℕ) : PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*Rj j) ⊆ D := by
    apply PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_mono
    exact mul_le_mul_of_nonneg_left (hRle j) (by norm_num)
  have hQsubset (j : ℕ) (e : ℝ) (he0 : tstar ≤ e)
      (he1 : e ≤ tstar+H0/2) : Q j e ⊆ U := by
    intro z hz
    change z.1 ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*Rj j) ∧
      z.2 ∈ Ioo (e-Hj j) e at hz
    have hbottom : tstar-H0 ≤ e-Hj j := by linarith [hHle j]
    exact ⟨hDle j hz.1,⟨lt_of_le_of_lt hbottom hz.2.1,
      lt_of_lt_of_le hz.2.2 he1⟩⟩
  have hfinite : ∀ j : ℕ, ∀ e : ℝ, tstar ≤ e → e ≤ tstar+H0/2 →
      ∃ m M : ℝ, M-m=ωj j ∧
        ∀ᵐ z ∂volume.restrict (Q j e), m ≤ u z ∧ u z ≤ M := by
    intro j
    induction j with
    | zero =>
      intro e he0 he1
      refine ⟨-ω0/2,ω0/2,by ring,?_⟩
      have hbound := ae_mono (Measure.restrict_mono (hQsubset 0 e he0 he1) le_rfl) huBound
      filter_upwards [hbound] with z hz
      have habs := abs_le.mp hz
      constructor <;> linarith [habs.1,habs.2,hamp]
    | succ j ih =>
      intro e he0 he1
      obtain ⟨m,M,hgap,hbound⟩ := ih e he0 he1
      let s : ℝ := e-Hj j
      have hsH : s+Hj j=e := by dsimp [s]; ring
      have hDsub : PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*Rj j) ⊆ D := hDle j
      have htimeE : Ioo s e ⊆ Ioo (tstar-H0) (tstar+H0/2) := by
        intro t ht
        have hbottom : tstar-H0 ≤ s := by dsimp [s]; linarith [hHle j]
        exact ⟨lt_of_le_of_lt hbottom ht.1,lt_of_lt_of_le ht.2 he1⟩
      have hEnergyJE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*Rj j)) s e u G :=
        (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict (h := hEnergy) hDsub htimeE)
      have hEnergyJ : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*Rj j)) s (s+Hj j) u G := by
        simpa only [hsH] using hEnergyJE
      have hQeq : Q j e = PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*Rj j) ×ˢ Ioo s (s+Hj j) := by
        ext z
        simp only [Q,Set.mem_prod,Set.mem_Ioo]
        constructor
        · rintro ⟨hx,htl,htr⟩
          exact ⟨hx,by simpa [s] using htl,by rw [hsH]; exact htr⟩
        · rintro ⟨hx,htl,htr⟩
          exact ⟨hx,by simpa [s] using htl,by rw [← hsH]; exact htr⟩
      have hboundJ : ∀ᵐ z ∂volume.restrict
          (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*Rj j) ×ˢ Ioo s (s+Hj j)),m ≤ u z ∧ u z ≤ M := by
        simpa only [hQeq] using hbound
      have hQsubU : PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*Rj j) ×ˢ Ioo s (s+Hj j) ⊆ U := by
        rw [← hQeq]
        exact hQsubset j e he0 he1
      have hfmeasJ : AEStronglyMeasurable f (volume.restrict
          (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*Rj j) ×ˢ Ioo s (s+Hj j))) :=
        hfmeas.mono_measure (Measure.restrict_mono hQsubU le_rfl)
      have hfBoundJ : ∀ᵐ z ∂volume.restrict
          (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*Rj j) ×ˢ Ioo s (s+Hj j)),|f z|≤F :=
        ae_mono (Measure.restrict_mono hQsubU le_rfl) hfBound
      have heqJ := PParabolic.Regularity.Internal.LocalEnergy.Weak.forced_equation_restrict_tests hQsubU heq
      have hstepJ := hstep x0 (Rj j) (ωj j) s m M F
        (hRpos j) (hωpos j) hgap hF u f G hEnergyJ hfmeasJ hfBoundJ heqJ hboundJ
        (hforces j)
      obtain ⟨m',M',_hmle,_hMle,hgap',hreceiver⟩ := hstepJ
      have hintrinsic : 0 < (ωj j)^(2-p.val)*(Rj j)^p.val := by positivity
      have hHnext : Hj (j+1) ≤ (ωj j)^(2-p.val)*(Rj j)^p.val := by
        rw [hHrec j]
        have hfactor : Hj j*ρ = (K*ρ)*((ωj j)^(2-p.val)*(Rj j)^p.val) := by
          dsimp [Hj,ρ]
          ring
        rw [hfactor]
        have hmul : (K*ρ)*((ωj j)^(2-p.val)*(Rj j)^p.val) ≤
            1*((ωj j)^(2-p.val)*(Rj j)^p.val) :=
          mul_le_mul_of_nonneg_right hKρ hintrinsic.le
        simpa only [one_mul] using hmul
      have hRnext : 8*Rj (j+1) ≤ 2*Rj j := by
        rw [hRrec]
        nlinarith [h8σ,hRpos j]
      have hreceiverSub : Q (j+1) e ⊆
          ({x : PParabolic.Space n | PParabolic.spatialLength (x-x0)<2*Rj j} ×ˢ
            Ioo (s+Hj j-(ωj j)^(2-p.val)*(Rj j)^p.val) (s+Hj j)) := by
        intro z hz
        change z.1 ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*Rj (j+1)) ∧
          z.2 ∈ Ioo (e-Hj (j+1)) e at hz
        have hlower : e-Hj (j+1) ≥
            (s+Hj j)-(ωj j)^(2-p.val)*(Rj j)^p.val := by
          rw [hsH]
          linarith [hHnext]
        have hupper : z.2 < s+Hj j := by rw [hsH]; exact hz.2.2
        exact ⟨PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_mono x0 hRnext hz.1,
          ⟨lt_of_le_of_lt hlower hz.2.1,hupper⟩⟩
      have hnextBound : ∀ᵐ z ∂volume.restrict (Q (j+1) e),m' ≤ u z ∧ u z ≤ M' :=
        ae_mono (Measure.restrict_mono hreceiverSub le_rfl) hreceiver
      have hgapNext : M'-m'=ωj (j+1) := by rw [hωrec]; exact hgap'
      exact ⟨m',M',hgapNext,hnextBound⟩
  let e : ℕ → ℝ := fun j => tstar+Hj j/2
  have he0 (j : ℕ) : tstar ≤ e j := by dsimp [e]; linarith [hHpos j]
  have he1 (j : ℕ) : e j ≤ tstar+H0/2 := by dsimp [e]; linarith [hHle j]
  choose lo hi hgap hbound using fun j => hfinite j (e j) (he0 j) (he1 j)
  let midpoint : ℕ → ℝ := fun j => (lo j+hi j)/2
  have hbottom (j : ℕ) : e j-Hj j=tstar-Hj j/2 := by dsimp [e]; ring
  have hgapExplicit (j : ℕ) : hi j-lo j=θ^j*ω0 := by simpa [ωj] using hgap j
  have hboundN (j : ℕ) : ∀ᵐ z ∂volume.restrict (N j),lo j≤u z∧u z≤hi j := by
    simpa only [N,Q,hbottom,e] using hbound j
  have hNopen (j : ℕ) : IsOpen (N j) := by
    exact (PParabolic.Regularity.Internal.LocalEnergy.Hot.isOpen_spatialBall x0 (8*Rj j)).prod isOpen_Ioo
  have hNcenter (j : ℕ) : (x0,tstar) ∈ N j := by
    constructor
    · change PParabolic.spatialLength (x0-x0)<8*Rj j
      simp [PParabolic.Analysis.spatialLength_eq_norm]
      positivity
    · exact ⟨by linarith [hHpos j],by linarith [hHpos j]⟩
  have hpair (j k : ℕ) : ∃ a : ℝ,lo j≤a∧a≤hi j∧lo k≤a∧a≤hi k := by
    let O : Set (PParabolic.Space n × ℝ) := N j ∩ N k
    have hOopen : IsOpen O := (hNopen j).inter (hNopen k)
    have hOne : volume O ≠ 0 := hOopen.measure_ne_zero volume ⟨(x0,tstar),⟨hNcenter j,hNcenter k⟩⟩
    have hbj : ∀ᵐ z ∂volume.restrict O,lo j≤u z∧u z≤hi j :=
      ae_mono (Measure.restrict_mono Set.inter_subset_left le_rfl) (hboundN j)
    have hbk : ∀ᵐ z ∂volume.restrict O,lo k≤u z∧u z≤hi k :=
      ae_mono (Measure.restrict_mono Set.inter_subset_right le_rfl) (hboundN k)
    obtain ⟨z,_hzO,hz⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hOne (hbj.and hbk)
    exact ⟨u z,hz.1.1,hz.1.2,hz.2.1,hz.2.2⟩
  have hθpow : Tendsto (fun j : ℕ => θ^j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hθpos.le hθlt
  have hwidthlim : Tendsto (fun j : ℕ => θ^j*ω0) atTop (𝓝 0) := by
    simpa [mul_comm] using (tendsto_const_nhds.mul hθpow)
  have hmidCauchy : CauchySeq midpoint := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hnear : ∀ᶠ j : ℕ in atTop, dist (θ^j*ω0) 0 < ε :=
      (Metric.tendsto_nhds.1 hwidthlim) ε hε
    obtain ⟨N0,hN0⟩ := Filter.eventually_atTop.1 hnear
    refine ⟨N0,?_⟩
    intro j hj k hk
    have hjw : θ^j*ω0<ε := by
      have hh := hN0 j hj
      rw [Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg (pow_nonneg hθpos.le j) hω0.le)] at hh
      exact hh
    have hkw : θ^k*ω0<ε := by
      have hh := hN0 k hk
      rw [Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg (pow_nonneg hθpos.le k) hω0.le)] at hh
      exact hh
    have hdist : dist (midpoint j) (midpoint k) ≤ ((θ^j*ω0)+(θ^k*ω0))/2 := by
      rw [Real.dist_eq,abs_le]
      constructor
      · obtain ⟨a,haj,hja,hak,hka⟩ := hpair j k
        dsimp [midpoint]
        have hgj := hgapExplicit j
        have hgk := hgapExplicit k
        linarith [haj,hja,hak,hka,hgj,hgk]
      · obtain ⟨a,haj,hja,hak,hka⟩ := hpair j k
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
  have hlimitlo (j : ℕ) : lo j ≤ c := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hupperlim
    filter_upwards [] with k
    obtain ⟨a,haj,hja,hak,hka⟩ := hpair j k
    have hmidhi : midpoint k+(θ^k*ω0)/2=hi k := by
      dsimp [midpoint]
      rw [← hgapExplicit k]
      ring
    calc
      lo j ≤ hi k := le_trans haj hka
      _ = midpoint k+(θ^k*ω0)/2 := hmidhi.symm
  have hlimithi (j : ℕ) : c ≤ hi j := by
    apply le_of_tendsto_of_tendsto hlowerlim tendsto_const_nhds
    filter_upwards [] with k
    obtain ⟨a,haj,hja,hak,hka⟩ := hpair j k
    have hmidlo : midpoint k-(θ^k*ω0)/2=lo k := by
      dsimp [midpoint]
      rw [← hgapExplicit k]
      ring
    calc
      midpoint k-(θ^k*ω0)/2 = lo k := hmidlo
      _ ≤ hi j := le_trans hak hja
  have hσpow : Tendsto (fun j : ℕ => σ^j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hσ.le hσlt
  have hRlim : Tendsto (fun j : ℕ => σ^j*R) atTop (𝓝 0) := by
    simpa [mul_comm] using (tendsto_const_nhds.mul hσpow)
  have hρpow : Tendsto (fun j : ℕ => ρ^j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρpos.le hρlt
  have hHlim : Tendsto (fun j : ℕ => K*(θ^j*ω0)^(2-p.val)*(σ^j*R)^p.val)
      atTop (𝓝 0) := by
    simpa [Hj,Rj,ωj,H0,hHgeom] using (tendsto_const_nhds.mul hρpow)
  refine ⟨lo,hi,c,hgapExplicit,?_,hpair,?_,?_,?_,hRlim,hHlim⟩
  · intro j
    simpa only [N,Rj,Hj,ωj] using hboundN j
  · simpa only [midpoint] using hmidCauchy
  · simpa only [midpoint] using hmidlim
  · intro j
    exact ⟨hlimitlo j,hlimithi j⟩

end Wiener.LocalEnergy.Weak
end
