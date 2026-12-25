/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Continuity.HomogeneousRegularity.Predicate
public import PParabolic.Regularity.Continuity.HomogeneousRegularity.SingularRepresentative
public import PParabolic.Regularity.Continuity.HomogeneousRegularity.SingularCommonModulus
public import PParabolic.Regularity.Continuity.HomogeneousRegularity.SingularCompactness
public import PParabolic.Regularity.Degenerate.ForcedOscillationConstruction
public import PParabolic.Regularity.Degenerate.ExponentialSupersolutionTransport
public import PParabolic.Equation.Weak.Basic.Restriction
public import PParabolic.Regularity.Comparison.DegenerateStartingCylinder
public import PParabolic.Equation.Weak.ParabolicDifferentiation
public import PParabolic.Equation.Weak.Continuous.SliceTransfer
public import PParabolic.FunctionSpaces.TimeDependent.StandardAnalysis
import Mathlib.Topology.Order
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak

/-! Centered finite homogeneous iteration from the source constructor. -/
public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Weak

private theorem existsUnique_common_point_of_pairwise_intersecting_intervals
    (l h : ℕ → ℝ)
    (hpair : ∀ j k, ∃ x, l j ≤ x ∧ x ≤ h j ∧ l k ≤ x ∧ x ≤ h k)
    (hwidth : Tendsto (fun j => h j - l j) atTop (𝓝 0)) :
    ∃! c : ℝ, ∀ j, l j ≤ c ∧ c ≤ h j := by
  classical
  let S : Set ℝ := Set.range l
  have hSupper : BddAbove S := by
    refine ⟨h 0, ?_⟩
    rintro x ⟨j, rfl⟩
    obtain ⟨y, hly, _, _, hy0⟩ := hpair j 0
    exact le_trans hly hy0
  have hSnonempty : S.Nonempty := ⟨l 0, ⟨0, rfl⟩⟩
  have hcenter : ∀ j, l j ≤ sSup S ∧ sSup S ≤ h j := by
    intro j
    refine ⟨le_csSup hSupper ⟨j, rfl⟩, ?_⟩
    apply csSup_le hSnonempty
    rintro x ⟨k, rfl⟩
    obtain ⟨y, hky, _, _, hyj⟩ := hpair k j
    exact le_trans hky hyj
  refine ⟨sSup S, hcenter, ?_⟩
  intro b hb
  by_contra hne
  have hab : sSup S ≠ b := by simpa [eq_comm] using hne
  have habpos : 0 < |sSup S-b| := abs_pos.mpr (sub_ne_zero.mpr hab)
  have hsmall : ∀ᶠ j : ℕ in atTop, h j - l j < |sSup S-b|/2 := by
    have hnear : ∀ᶠ j : ℕ in atTop, dist (h j-l j) 0 < |sSup S-b|/2 :=
      (Metric.tendsto_nhds.1 hwidth) (|sSup S-b|/2) (half_pos habpos)
    filter_upwards [hnear] with j hj
    obtain ⟨_, hlj, hxj, _, _⟩ := hpair j j
    have hnonneg : 0 ≤ h j-l j := by linarith
    have hj' : |h j-l j| < |sSup S-b|/2 := by
      simpa only [Real.dist_eq, sub_zero] using hj
    rw [abs_of_nonneg hnonneg] at hj'
    exact hj'
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hsmall
  have hdist : |sSup S-b| ≤ h N-l N := by
    rw [abs_le]
    constructor <;> linarith [hcenter N, hb N]
  have hlt := hN N le_rfl
  linarith

private theorem tendsto_scaled_geometric_clock (C ρ : ℝ)
    (hρ : 0 ≤ ρ) (hρone : ρ < 1) :
    Tendsto (fun j : ℕ => C * ρ^j) atTop (𝓝 0) := by
  have hpow : Tendsto (fun j : ℕ => ρ^j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ hρone
  simpa only [mul_zero] using tendsto_const_nhds.mul hpow

private theorem exists_degenerate_iteration_scales
    (p θ : ℝ) (hp : 2 < p) (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ σ q : ℝ, 0 < σ ∧ 8*σ < 1 ∧
      θ^(2-p)*σ^p < 1/2 ∧ σ^p ≤ θ^(p-1) ∧
      q = p+(2-p)*Real.log θ/Real.log σ ∧ 1 < q := by
  let a : ℝ := (p-1)/p
  let σ : ℝ := θ^a/8
  let q : ℝ := p+(2-p)*Real.log θ/Real.log σ
  have hp0 : 0 < p := by linarith
  have ha : 0 < a := by dsimp [a]; exact div_pos (by linarith) hp0
  have hθa : θ^a < 1 := Real.rpow_lt_one hθ.le hθ1 ha
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have h8σ : 8*σ < 1 := by
    have hscaled : 8*σ = θ^a := by dsimp [σ]; ring
    rw [hscaled]
    exact hθa
  have hσlt : σ < 1 := by nlinarith
  have hlogθ : Real.log θ < 0 := Real.log_neg hθ hθ1
  have hlogσ : Real.log σ < 0 := Real.log_neg hσ hσlt
  have hlogσne : Real.log σ ≠ 0 := hlogσ.ne
  have ha_mul : a*p=p-1 := by dsimp [a]; field_simp [hp0.ne']
  have hσpow : σ^p=θ^(p-1)/(8:ℝ)^p := by
    dsimp [σ]
    rw [Real.div_rpow (Real.rpow_nonneg hθ.le a) (by norm_num : (0:ℝ) ≤ 8)]
    rw [← Real.rpow_mul hθ.le, ha_mul]
  have h8p : (8:ℝ)^p = 8*8^(p-1) := by
    calc
      (8:ℝ)^p = 8^(1+(p-1)) := by congr 1; ring
      _ = 8^1*8^(p-1) := Real.rpow_add (by norm_num : 0 < (8:ℝ)) 1 (p-1)
      _ = 8*8^(p-1) := by rw [Real.rpow_one]
  have h8pminus : 1 < (8:ℝ)^(p-1) := Real.one_lt_rpow (by norm_num) (by linarith)
  have h8pgt : 8 < (8:ℝ)^p := by rw [h8p]; nlinarith [h8pminus]
  have h8pow : 1 < (8:ℝ)^p := lt_trans (by norm_num) h8pgt
  have hθp : 0 < θ^(p-1) := Real.rpow_pos_of_pos hθ _
  have hσpowLe : σ^p ≤ θ^(p-1) := by
    rw [hσpow]
    have h8pow0 : 0 < (8:ℝ)^p := Real.rpow_pos_of_pos (by norm_num) _
    rw [div_le_iff₀ h8pow0]
    nlinarith
  have hforce : θ^(2-p)*σ^p < 1/2 := by
    rw [hσpow]
    have hsum : (2-p)+(p-1)=1 := by ring
    have hpowprod : θ^(2-p)*θ^(p-1)=θ := by
      rw [← Real.rpow_add hθ]
      rw [hsum, Real.rpow_one]
    calc
      θ^(2-p)*(θ^(p-1)/(8:ℝ)^p) =
          (θ^(2-p)*θ^(p-1))/(8:ℝ)^p := by ring
      _ = θ/(8:ℝ)^p := by rw [hpowprod]
      _ < 1/2 := by
        rw [div_lt_iff₀ (Real.rpow_pos_of_pos (by norm_num : 0 < (8:ℝ)) p)]
        nlinarith [hθ1, h8pgt]
  have hlogσeq : Real.log σ = a*Real.log θ-Real.log 8 := by
    dsimp [σ]
    rw [Real.log_div (Real.rpow_pos_of_pos hθ a).ne' (by norm_num : (8:ℝ) ≠ 0),
      Real.log_rpow hθ]
  have hlog8 : 0 < Real.log (8:ℝ) := Real.log_pos (by norm_num)
  have hlogσlt : Real.log σ < a*Real.log θ := by rw [hlogσeq]; linarith
  have hratio : Real.log θ/Real.log σ < 1/a := by
    have hc : (1/a)*Real.log σ < Real.log θ := by
      calc
        (1/a)*Real.log σ < (1/a)*(a*Real.log θ) :=
          mul_lt_mul_of_pos_left hlogσlt (one_div_pos.mpr ha)
        _ = Real.log θ := by field_simp [ha.ne']
    by_contra hnot
    have hge : 1/a ≤ Real.log θ/Real.log σ := le_of_not_gt hnot
    have hmul := mul_le_mul_of_nonpos_right hge hlogσ.le
    have heq : (Real.log θ/Real.log σ)*Real.log σ = Real.log θ := by
      field_simp [hlogσne]
    nlinarith [hmul, heq, hc]
  have hqlo : p+(2-p)*(Real.log θ/Real.log σ) > p+(2-p)/a := by
    have hmul := mul_lt_mul_of_neg_left hratio (sub_neg.mpr hp)
    rw [gt_iff_lt]
    calc
      p+(2-p)/a = p+(2-p)*(1/a) := by congr 1; ring
      _ < p+(2-p)*(Real.log θ/Real.log σ) := by
        simpa [add_comm] using add_lt_add_left hmul p
  have hbase : p+(2-p)/a = p/(p-1) := by
    dsimp [a]
    field_simp [hp0.ne', (show p-1 ≠ 0 by linarith)]
    ring
  have hpquot : 1 < p/(p-1) := by
    rw [one_lt_div (by linarith : 0 < p-1)]
    linarith
  refine ⟨σ,q,hσ,h8σ,hforce,hσpowLe,rfl,?_⟩
  dsimp [q]
  have hqlo' : p/(p-1) < p+(2-p)*(Real.log θ/Real.log σ) := by
    rw [gt_iff_lt] at hqlo
    rw [hbase] at hqlo
    exact hqlo
  calc
    1 < p/(p-1) := hpquot
    _ < p+(2-p)*Real.log θ/Real.log σ := by
      convert hqlo' using 1
      field_simp [hlogσne]

private theorem degenerate_iteration_ratio_lt_one
    (K θ σ p : ℝ) (hK : 1 < K) (hθ : 0 < θ) (hσ : 0 < σ)
    (_hp : 2 < p) (hscale : K * θ^(2-p) * σ^p ≤ 1) :
    0 < θ^(2-p) * σ^p ∧ θ^(2-p) * σ^p < 1 := by
  have hpθ : 0 < θ^(2-p) := Real.rpow_pos_of_pos hθ _
  have hpσ : 0 < σ^p := Real.rpow_pos_of_pos hσ _
  have hρ : 0 < θ^(2-p) * σ^p := mul_pos hpθ hpσ
  have hstrict : θ^(2-p) * σ^p < K * (θ^(2-p) * σ^p) := by
    have hmul := mul_pos hρ (sub_pos.mpr hK)
    nlinarith
  constructor
  · exact hρ
  · calc
      θ^(2-p) * σ^p < K * (θ^(2-p) * σ^p) := hstrict
      _ = K * θ^(2-p) * σ^p := by ring
      _ ≤ 1 := hscale

private theorem exists_degenerate_iteration_scales_with_K
    (p θ K : ℝ) (hp : 2 < p) (hθ : 0 < θ) (hθ1 : θ < 1) (hK : 1 < K) :
    ∃ σ q : ℝ, 0 < σ ∧ 8*σ < 1 ∧
      K*θ^(2-p)*σ^p ≤ 1 ∧ σ^p ≤ θ^(p-1) ∧
      q = p+(2-p)*Real.log θ/Real.log σ ∧ 1 < q := by
  obtain ⟨σ₀,q₀,hσ₀,h8σ₀,hforce₀,hpow₀,hq₀,hqgt₀⟩ :=
    exists_degenerate_iteration_scales p θ hp hθ hθ1
  let σ : ℝ := σ₀/(K+1)
  let q : ℝ := p+(2-p)*Real.log θ/Real.log σ
  have hKpos : 0 < K := by linarith
  have hden : 1 < K+1 := by linarith
  have hdenpos : 0 < K+1 := by linarith
  have hσ : 0 < σ := by dsimp [σ]; exact div_pos hσ₀ hdenpos
  have hσle : σ ≤ σ₀ := by
    dsimp [σ]
    rw [div_le_iff₀ hdenpos]
    nlinarith [hσ₀]
  have h8σ : 8*σ < 1 := by
    have hscaled : 8*σ = (8*σ₀)/(K+1) := by dsimp [σ]; ring
    rw [hscaled, div_lt_one hdenpos]
    nlinarith [h8σ₀, hden]
  have hp0 : 0 < p := by linarith
  have hpowmono : σ^p ≤ σ₀^p := Real.rpow_le_rpow (le_of_lt hσ) hσle hp0.le
  have hpow : σ^p ≤ θ^(p-1) := le_trans hpowmono hpow₀
  have hratioK : K/(K+1)^p < 1 := by
    have hbase : 1 < K+1 := hden
    have hexp : 0 < p-1 := by linarith
    have hfac : (K+1)^p = (K+1)*(K+1)^(p-1) := by
      calc
        (K+1)^p = (K+1)^(1+(p-1)) := by congr 1; ring
        _ = (K+1)^1*(K+1)^(p-1) := Real.rpow_add hdenpos 1 (p-1)
        _ = (K+1)*(K+1)^(p-1) := by rw [Real.rpow_one]
    have hpowgt : 1 < (K+1)^(p-1) := Real.one_lt_rpow hbase hexp
    have hdenpow : K < (K+1)^p := by rw [hfac]; nlinarith
    exact (div_lt_one (Real.rpow_pos_of_pos hdenpos p)).2 hdenpow
  have hthetaforcepos : 0 < θ^(2-p)*σ₀^p :=
    mul_pos (Real.rpow_pos_of_pos hθ _) (Real.rpow_pos_of_pos hσ₀ _)
  have hforce : K*θ^(2-p)*σ^p ≤ 1 := by
    have hσpow : σ^p = σ₀^p/(K+1)^p := by
      dsimp [σ]
      rw [Real.div_rpow hσ₀.le hdenpos.le p]
    rw [hσpow]
    have hprod : K*θ^(2-p)*(σ₀^p/(K+1)^p) =
        (K/(K+1)^p)*(θ^(2-p)*σ₀^p) := by ring
    rw [hprod]
    have hlt : (K/(K+1)^p)*(θ^(2-p)*σ₀^p) < 1/2 := by
      calc
        (K/(K+1)^p)*(θ^(2-p)*σ₀^p) < 1*(θ^(2-p)*σ₀^p) :=
          mul_lt_mul_of_pos_right hratioK hthetaforcepos
        _ < 1/2 := by simpa using hforce₀
    linarith
  have hlogθ : Real.log θ < 0 := Real.log_neg hθ hθ1
  have hσ₀lt : σ₀ < 1 := by nlinarith [h8σ₀]
  have hlogσ₀ : Real.log σ₀ < 0 := Real.log_neg hσ₀ hσ₀lt
  have hσlt₀ : σ < σ₀ := by
    dsimp [σ]
    exact div_lt_self hσ₀ hden
  have hσlt : σ < 1 := lt_trans hσlt₀ hσ₀lt
  have hlogσ : Real.log σ < Real.log σ₀ :=
    Real.strictMonoOn_log hσ hσ₀ hσlt₀
  have hlogσneg : Real.log σ < 0 := lt_trans hlogσ hlogσ₀
  have hdenσ : 0 < -Real.log σ := neg_pos.mpr hlogσneg
  have hdenσ₀ : 0 < -Real.log σ₀ := neg_pos.mpr hlogσ₀
  have hlogratio : (-Real.log θ)/(-Real.log σ) <
      (-Real.log θ)/(-Real.log σ₀) := by
    apply (div_lt_div_iff₀ hdenσ hdenσ₀).2
    exact mul_lt_mul_of_pos_left (neg_lt_neg hlogσ) (neg_pos.mpr hlogθ)
  have hratio : Real.log θ/Real.log σ < Real.log θ/Real.log σ₀ := by
    have hleft : (-Real.log θ)/(-Real.log σ) = Real.log θ/Real.log σ := by field_simp
    have hright : (-Real.log θ)/(-Real.log σ₀) = Real.log θ/Real.log σ₀ := by field_simp
    rw [← hleft, ← hright]
    exact hlogratio
  have hqgt : 1 < q := by
    dsimp [q]
    have hmul := mul_lt_mul_of_neg_left hratio (sub_neg.mpr hp)
    have hq0 : p+(2-p)*Real.log θ/Real.log σ₀ = q₀ := hq₀.symm
    have hleft : p+(2-p)*Real.log θ/Real.log σ₀ =
        p+(2-p)*(Real.log θ/Real.log σ₀) := by
      congr 1
      field_simp [hlogσ₀.ne]
    have hright : p+(2-p)*Real.log θ/Real.log σ =
        p+(2-p)*(Real.log θ/Real.log σ) := by
      congr 1
      field_simp [hlogσ.ne]
    have hqstrict : p+(2-p)*Real.log θ/Real.log σ₀ < p+(2-p)*Real.log θ/Real.log σ := by
      calc
        p+(2-p)*Real.log θ/Real.log σ₀ =
            p+(2-p)*(Real.log θ/Real.log σ₀) := hleft
        _ < p+(2-p)*(Real.log θ/Real.log σ) := by simpa [add_comm] using add_lt_add_left hmul p
        _ = p+(2-p)*Real.log θ/Real.log σ := hright.symm
    exact lt_trans hqgt₀ (by rw [← hq0]; exact hqstrict)
  exact ⟨σ,q,hσ,h8σ,hforce,hpow,rfl,hqgt⟩


private abbrev DegenerateConstruction (n : ℕ) (p : PParabolic.Exponent) : Prop :=
    ∃ C1 C2 K cf θ ε c0 c1 c2 κ : ℝ,
      0 < C1 ∧ 0 < C2 ∧ 1 < K ∧ 0 < cf ∧ θ ∈ Ioo 0 1 ∧
      ε ∈ Ioo 0 1 ∧ 0 < c0 ∧ 0 < c1 ∧ 0 < c2 ∧ 0 < κ ∧
      c0=(4*C2)⁻¹ ∧ ε<c0 ∧ θ=1-ε/2 ∧
      (C1/K)^(1/(p.val-2)) ≤ 1/4 ∧ K ≥ c2+2 ∧
      cf*K ≤ 1 ∧ cf*K ≤ ε/2 ∧ κ*ε^(2-p.val)*(4:ℝ)^p.val ≥ K+c2 ∧
    ∀ (x0 : PParabolic.Space n) (R ω s m M F : ℝ),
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
        (∀ ρ : ℝ, 0 < ρ → ρ < 8*R →
          MemLp (fun x => u (x,s)) 2
            (volume.restrict {x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < ρ}) ∧
          Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
            ∫⁻ t in Ioo s (s+h), eLpNorm (fun x => u (x,t)-u (x,s)) 2
              (volume.restrict {x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < ρ}))
              (𝓝[>] 0) (𝓝 0)) →
        ∃ (v : PParabolic.Space n × ℝ → ℝ) (J : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
          ((v=(fun z => u z-m+F*(z.2-s)) ∧ J=G) ∨
            (v=(fun z => M-u z+F*(z.2-s)) ∧ J=(fun z => -G z))) ∧
          PParabolic.IsWeakSupersolutionWith p Q v J ∧
          (∀ᵐ z ∂volume.restrict Q, 0 ≤ v z ∧ v z ≤ 2*ω) ∧
          let A0 := (volume {x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < R}).toReal⁻¹ *
            ∫ x in {x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < R}, v (x,s)
          let τ := min H (C1*R^p.val*A0^(2-p.val))
          ω/2 ≤ A0 ∧ A0 ≤ 2*ω ∧
          c1*ω^(2-p.val)*R^p.val ≤ τ ∧ τ ≤ c2*ω^(2-p.val)*R^p.val ∧
          (∀ᵐ z ∂volume.restrict
            ({x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < 4*R} ×ˢ Ioo (s+τ/2) (s+τ)),
              c0*ω ≤ v z) ∧
          ∃ t ∈ Ioo (s+3*τ/4) (s+τ),
            (∀ ρ : ℝ, 0 < ρ → ρ < 8*R →
              MemLp (fun x => v (x,t)) p.q
                (volume.restrict {x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < ρ}) ∧
              Tendsto (fun h : ℝ => ENNReal.ofReal ((2*h)⁻¹) *
                ∫⁻ a in Ioo (t-h) (t+h), ∫⁻ x in {x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < ρ},
                  ENNReal.ofReal (|v (x,a)-v (x,t)|^p.val)) (𝓝[>] 0) (𝓝 0)) ∧
            (∀ᵐ x ∂volume.restrict {x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < 4*R},
              c0*ω ≤ v (x,t)) ∧
            (∀ᵐ z ∂volume.restrict
              ({x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < 2*R} ×ˢ Ioo t (s+H)), ε*ω ≤ v z) ∧
            ((∀ᵐ z ∂volume.restrict
              ({x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < 2*R} ×ˢ
                Ioo (s+H-ω^(2-p.val)*R^p.val) (s+H)), m+ε*ω/2 ≤ u z ∧ u z ≤ M) ∨
             (∀ᵐ z ∂volume.restrict
              ({x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < 2*R} ×ˢ
                Ioo (s+H-ω^(2-p.val)*R^p.val) (s+H)), m ≤ u z ∧ u z ≤ M-ε*ω/2))

private theorem exists_degenerate_small_scales
    (p θ K : ℝ) (hp : 2 < p) (hθ : θ ∈ Ioo 0 1) (hK : 1 < K) :
    ∃ σ q : ℝ, 0 < σ ∧ 8*σ < 1 ∧
      K*θ^(2-p)*σ^p < 1/2 ∧ σ^p ≤ θ^(p-1) ∧
      q = p+(2-p)*Real.log θ/Real.log σ ∧ 1 < q := by
  obtain ⟨σ,q,hσ,h8σ,hforce,hpow,hq,hqgt⟩ :=
    exists_degenerate_iteration_scales_with_K p θ (4*K) hp hθ.1 hθ.2 (by linarith)
  refine ⟨σ,q,hσ,h8σ,?_,hpow,hq,hqgt⟩
  nlinarith

private theorem raw_homogeneous_equation_restrict {n : ℕ} {p : PParabolic.Exponent}
    {U V : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n} (h : PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn p U u G)
    (hVU : V ⊆ U) (φ : PParabolic.Analysis.smoothTestSubmodule V) :
    Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val) (volume.restrict V) ∧
      (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z ∂volume.restrict V) = 0 := by
  let ψ : PParabolic.Analysis.smoothTestSubmodule U :=
    ⟨φ.val, φ.property.1, φ.property.2.1, φ.property.2.2.trans hVU⟩
  have hψ := h.2 ψ
  refine ⟨hψ.1.mono_measure (Measure.restrict_mono hVU le_rfl), ?_⟩
  have hV : (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z ∂volume.restrict V) =
      ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z ∂volume := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u G φ.val
      (fun hs => hz (φ.property.2.2 hs))
  have hU : (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z ∂volume.restrict U) =
      ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z ∂volume := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u G φ.val
      (fun hs => hz (hVU (φ.property.2.2 hs)))
  rw [hV, ← hU]
  exact hψ.2

private theorem l2_lebesgue_slice_right_integral {n : ℕ}
    {D : Set (PParabolic.Space n)} {u : PParabolic.Space n × ℝ → ℝ} {t : ℝ}
    (hs : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice D u t 1) :
    Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
      ∫⁻ a in Ioo t (t+h), eLpNorm (fun x => u (x,a)-u (x,t)) 2
        (volume.restrict D)) (𝓝[>] 0) (𝓝 0) := by
  apply hs.2.congr'
  filter_upwards [] with h
  have hm := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measurePreserving_right_collar t (t+h)
  have heq := hm.lintegral_comp_emb (Homeomorph.addLeft t).measurableEmbedding
    (fun a => eLpNorm (fun x => u (x,a)-u (x,t)) 2 (volume.restrict D))
  rw [show t+h-t=h by ring] at heq
  simp only [one_mul]
  rw [heq]

private abbrev FixedTopIntervals (n : ℕ) (p : PParabolic.Exponent) : Prop :=
    ∃ K θ σ q : ℝ, 0 < K ∧ θ ∈ Ioo 0 1 ∧ 0 < σ ∧ 8*σ < 1 ∧
      θ^(2-p.val)*σ^p.val < 1/2 ∧
      q=p.val+(2-p.val)*Real.log θ/Real.log σ ∧ 1 < q ∧
    ∀ (R0 ω0 top : ℝ) (x0 : PParabolic.Space n), 0 < R0 → 0 < ω0 →
    let R := fun j : ℕ => σ^j*R0
    let ω := fun j : ℕ => θ^j*ω0
    let H := fun j : ℕ => K*(ω j)^(2-p.val)*(R j)^p.val
    let B := fun r : ℝ => {x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < r}
    ∀ U : Set (PParabolic.Space n × ℝ), IsOpen U →
    closure (B (8*R0)) ×ˢ Icc (top-H 0) top ⊆ U →
    ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
    PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn p U u G →
    (∀ᵐ z ∂volume.restrict U, |u z| ≤ ω0/2) →
    ∀ j, ∃ l h : ℝ, h-l=ω j ∧
      ∀ᵐ z ∂volume.restrict (B (8*R j) ×ˢ Ioo (top-H j) top),
        l ≤ u z ∧ u z ≤ h

private theorem exists_degenerate_fixed_top_iteration {n : ℕ}
    (p : PParabolic.Exponent) (hp : 2 < p.val) (construction : DegenerateConstruction n p) :
    FixedTopIntervals n p := by
  classical
  obtain ⟨C1,C2,K,cf,θ,ε,c0,c1,c2,κ,hC1,hC2,hK,hcf,hθ,hε,hc0,hc1,hc2,hκ,
    hc0eq,hεc0,hθeq,hKchoice,hKc2,hcfK1,hcfKε,hκchoice,hconstruct⟩ := construction
  have hKpos : 0 < K := by linarith only [hK]
  obtain ⟨σ,q,hσ,h8σ,hscale,hσforce,hq,hqgt⟩ :=
    exists_degenerate_small_scales p.val θ K hp hθ hK
  have hσlt : σ < 1 := by nlinarith only [h8σ,hσ]
  have hratioPos : 0 < θ^(2-p.val)*σ^p.val :=
    mul_pos (Real.rpow_pos_of_pos hθ.1 _) (Real.rpow_pos_of_pos hσ _)
  have hdecay : θ^(2-p.val)*σ^p.val < 1/2 := by nlinarith only [hscale,hK,hratioPos]
  refine ⟨K,θ,σ,q,hKpos,hθ,hσ,h8σ,hdecay,hq,hqgt,?_⟩
  intro R0 ω0 top x0 hR0 hω0
  dsimp only
  let R : ℕ → ℝ := fun j => σ^j*R0
  let ω : ℕ → ℝ := fun j => θ^j*ω0
  let H : ℕ → ℝ := fun j => K*(ω j)^(2-p.val)*(R j)^p.val
  let B : ℝ → Set (PParabolic.Space n) := fun r => {x | PParabolic.spatialLength (x-x0) < r}
  intro U hU hQ u G hu hbound j
  have hRpos (k : ℕ) : 0 < R k := mul_pos (pow_pos hσ k) hR0
  have hωpos (k : ℕ) : 0 < ω k := mul_pos (pow_pos hθ.1 k) hω0
  have hHpos (k : ℕ) : 0 < H k :=
    mul_pos (mul_pos hKpos (Real.rpow_pos_of_pos (hωpos k) _))
      (Real.rpow_pos_of_pos (hRpos k) _)
  have hRsucc (k : ℕ) : R (k+1)=σ*R k := by dsimp [R]; rw [pow_succ]; ring
  have hωsucc (k : ℕ) : ω (k+1)=θ*ω k := by dsimp [ω]; rw [pow_succ]; ring
  have hHsucc (k : ℕ) : H (k+1)=H k*(θ^(2-p.val)*σ^p.val) := by
    dsimp only [H]
    rw [hRsucc,hωsucc,Real.mul_rpow hθ.1.le (hωpos k).le,
      Real.mul_rpow hσ.le (hRpos k).le]
    ring
  have hHle (k : ℕ) : H k ≤ H 0 := by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [hHsucc]
      have hh := mul_lt_mul_of_pos_left hdecay (hHpos k)
      linarith only [hh,hHpos k,ih]
  have hRle (k : ℕ) : R k ≤ R0 := by
    dsimp [R]
    simpa using mul_le_mul_of_nonneg_right ((pow_le_one₀ hσ.le hσlt.le : σ^k ≤ 1)) hR0.le
  have hQk (k : ℕ) : closure (B (8*R k)) ×ˢ Icc (top-H k) top ⊆ U := by
    intro z hz
    apply hQ
    refine ⟨closure_mono (fun y hy => lt_of_lt_of_le hy
      (mul_le_mul_of_nonneg_left (hRle k) (by norm_num))) hz.1, ?_⟩
    constructor <;> linarith only [hz.2.1,hz.2.2,hHle k]
  let Q : ℕ → Set (PParabolic.Space n × ℝ) := fun k => B (8*R k) ×ˢ Ioo (top-H k) top
  have hQsub (k : ℕ) : Q k ⊆ U := fun z hz =>
    hQk k ⟨subset_closure hz.1,⟨hz.2.1.le,hz.2.2.le⟩⟩
  change ∃ l h : ℝ, h-l=ω j ∧ ∀ᵐ z ∂volume.restrict (Q j), l≤u z ∧ u z≤h
  induction j with
  | zero =>
    refine ⟨-ω0/2,ω0/2,?_,?_⟩
    · dsimp [ω]; ring
    · have hb := ae_mono (Measure.restrict_mono (hQsub 0) le_rfl) hbound
      filter_upwards [hb] with z hz
      simpa only [neg_div] using abs_le.mp hz
  | succ j ih =>
    obtain ⟨m,M,hwidth,hbounds⟩ := ih
    let s : ℝ := top-H j
    let D : Set (PParabolic.Space n) := B (8*R j)
    have hDopen : IsOpen D := by
      have hc : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength (x-x0)) := by
        simpa only [PParabolic.Analysis.spatialLength_eq_norm,Function.comp_apply,Pi.sub_apply,id_eq,PParabolic.HilbertVec.ofVecL_apply] using
          ((PParabolic.HilbertVec.ofVecL n).continuous.comp (continuous_id.sub continuous_const)).norm
      exact isOpen_lt hc continuous_const
    have hDc : IsCompact (closure D) :=
      PParabolic.Regularity.Internal.LocalEnergy.Power.isCompact_closure_spatialLength_ball x0 (8*R j)
    have hDf : volume D ≠ ∞ :=
      ne_of_lt ((measure_mono subset_closure).trans_lt hDc.measure_lt_top)
    let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDf
    let : IsFiniteMeasure (volume.restrict (Ioo s top)) :=
      isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
    have hst : s < top := by dsimp [s]; linarith only [hHpos j]
    have hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D s top u G := hu.1.2.2 D hDopen hDc s top hst (hQk j)
    have hp2 : (2 : ℝ≥0∞) ≤ p.q := by
      simpa [PParabolic.Exponent.q] using ENNReal.ofReal_le_ofReal hp.le
    let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s top) := by unfold PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure; infer_instance
    have hL2 : MemLp u 2 (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s top) := hE.value_memLp.mono_exponent hp2
    have hgood := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.ae_original_l2_lebesgue_slices D hDf s top u hL2
    let J := Ioo s ((s+top)/2)
    have hJsub : J ⊆ Ioo s top := fun t ht => ⟨ht.1,by dsimp [J] at ht; linarith only [ht.2,hst]⟩
    have hJvol : volume J ≠ 0 := by
      rw [Real.volume_Ioo]
      exact (ENNReal.ofReal_pos.mpr (by linarith only [hst] : 0 < (s+top)/2-s)).ne'
    have hμne : volume.restrict J ≠ 0 := by
      intro hz
      have hh := congrArg (fun μ : Measure ℝ => μ univ) hz
      exact hJvol (by simpa [Measure.restrict_apply_univ] using hh)
    let : NeBot (ae (volume.restrict J)) := ae_neBot.mpr hμne
    have hgoodJ := ae_restrict_of_ae_restrict_of_subset hJsub hgood
    obtain ⟨t,htgood,htJ⟩ := (hgoodJ.and (ae_restrict_mem measurableSet_Ioo)).exists
    have hts : s < t := htJ.1
    have htt : t < top := (hJsub htJ).2
    have hhalf : H j/2 < top-t := by dsimp [J,s] at htJ; linarith only [htJ.2]
    let den : ℝ := K*(ω j)^(2-p.val)
    let A : ℝ := (top-t)/den
    let r : ℝ := A^(1/p.val)
    have hden : 0 < den := mul_pos hKpos (Real.rpow_pos_of_pos (hωpos j) _)
    have hA : 0 < A := div_pos (sub_pos.mpr htt) hden
    have hr : 0 < r := Real.rpow_pos_of_pos hA _
    have hrpow : r^p.val=A := by
      dsimp [r]
      rw [← Real.rpow_mul hA.le,one_div,inv_mul_cancel₀ p.pos.ne',Real.rpow_one]
    have hAle : A ≤ (R j)^p.val := by
      apply (div_le_iff₀ hden).2
      have hH : H j=den*(R j)^p.val := rfl
      dsimp [s] at hts
      nlinarith only [hts,hH]
    have hrle : r ≤ R j := by
      have hh := Real.rpow_le_rpow hA.le hAle (one_div_nonneg.mpr p.pos.le)
      simpa only [r,one_div,Real.rpow_rpow_inv (hRpos j).le p.pos.ne'] using hh
    have hclock : t+K*(ω j)^(2-p.val)*r^p.val=top := by
      change t+den*r^p.val=top
      rw [hrpow]
      dsimp only [A]
      field_simp [hden.ne']; ring
    have htwo : (2:ℝ) < (2:ℝ)^p.val := by
      have hh : 1 < (2:ℝ)^(p.val-1) := Real.one_lt_rpow (by norm_num) (by linarith)
      have he : (2:ℝ)^p.val=2*2^(p.val-1) := by
        calc
          (2:ℝ)^p.val=2^(1+(p.val-1)) := by congr 1; ring
          _=2^1*2^(p.val-1) := Real.rpow_add (by norm_num) _ _
          _=2*2^(p.val-1) := by rw [Real.rpow_one]
      rw [he]
      linarith
    have hRhalf : (R j/2)^p.val < (R j)^p.val/2 := by
      rw [Real.div_rpow (hRpos j).le (by norm_num) p.val]
      exact div_lt_div_of_pos_left (Real.rpow_pos_of_pos (hRpos j) _) (by norm_num) htwo
    have hAhalf : (R j)^p.val/2 < r^p.val := by
      rw [hrpow]
      apply (lt_div_iff₀ hden).2
      change (R j)^p.val/2*den < top-t
      have he : (R j)^p.val/2*den=H j/2 := by dsimp [H,den]; ring
      rw [he]
      exact hhalf
    have hRr : R j/2 < r := by
      by_contra hh
      have hrsmall := Real.rpow_le_rpow hr.le (le_of_not_gt hh) p.pos.le
      linarith
    have hnextspace : 8*R (j+1) < 2*r := by
      rw [hRsucc]
      nlinarith only [h8σ,hRpos j,hRr]
    have hnexttime : H (j+1) < (ω j)^(2-p.val)*r^p.val := by
      have hscaled := mul_lt_mul_of_pos_right hscale (hHpos j)
      have hHnext : K*H (j+1) < H j/2 := by rw [hHsucc]; nlinarith only [hscaled]
      have htclock : K*((ω j)^(2-p.val)*r^p.val)=top-t := by linarith only [hclock]
      nlinarith only [hHnext,hhalf,htclock,hKpos]
    let Dr : Set (PParabolic.Space n) := B (8*r)
    have hDrD : Dr ⊆ D := by
      intro x hx
      change PParabolic.spatialLength (x-x0) < 8*r at hx
      change PParabolic.spatialLength (x-x0) < 8*R j
      exact lt_of_lt_of_le hx (by nlinarith only [hrle])
    have hEr : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p Dr t (t+K*(ω j)^(2-p.val)*r^p.val) u G := by
      rw [hclock]
      exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict (h := hE) hDrD (fun a ha => ⟨hts.trans ha.1,ha.2⟩))
    let Qr := Dr ×ˢ Ioo t (t+K*(ω j)^(2-p.val)*r^p.val)
    have hQrQ : Qr ⊆ Q j := by
      rw [show Qr=Dr ×ˢ Ioo t top by simp only [Qr,hclock]]
      intro z hz
      exact ⟨hDrD hz.1,hts.trans hz.2.1,hz.2.2⟩
    have hBottom : ∀ ρ : ℝ, 0 < ρ → ρ < 8*r →
        MemLp (fun x => u (x,t)) 2 (volume.restrict (B ρ)) ∧
        Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
          ∫⁻ a in Ioo t (t+h), eLpNorm (fun x => u (x,a)-u (x,t)) 2
            (volume.restrict (B ρ))) (𝓝[>] 0) (𝓝 0) := by
      intro ρ _hρ hρ
      have hBsub : B ρ ⊆ B (8*R j) := by
        intro x hx
        change PParabolic.spatialLength (x-x0) < ρ at hx
        change PParabolic.spatialLength (x-x0) < 8*R j
        exact lt_of_lt_of_le hx (by nlinarith only [hrle,hρ])
      have hs := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.l2_lebesgue_slice_mono hBsub htgood.1
      exact ⟨hs.1,l2_lebesgue_slice_right_integral hs⟩
    have hPDE : ∀ φ : PParabolic.Analysis.smoothTestSubmodule Qr,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val) (volume.restrict Qr) ∧
        Integrable (fun z => (0:ℝ)*φ.val z) (volume.restrict Qr) ∧
        (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z ∂volume.restrict Qr)=
          ∫ z, (0:ℝ)*φ.val z ∂volume.restrict Qr := by
      intro φ
      obtain ⟨hi,he⟩ := raw_homogeneous_equation_restrict hu (hQrQ.trans (hQsub j)) φ
      refine ⟨hi,?_,?_⟩
      · apply (hi.sub hi).congr
        filter_upwards [] with z
        simp only [Pi.sub_apply,sub_self,zero_mul]
      · simpa only [zero_mul,integral_zero] using he
    obtain ⟨v,g,hvg,hvs,hvb,hrest⟩ := hconstruct x0 r (ω j) t m M 0 hr (hωpos j) hwidth
      (by norm_num) u (fun _ => 0) G hEr aestronglyMeasurable_const (by simp) hPDE
      (ae_mono (Measure.restrict_mono hQrQ le_rfl) hbounds)
      (by have hh := mul_pos hcf (Real.rpow_pos_of_pos (hωpos j) (p.val-1)); simpa using hh.le)
      hBottom
    rcases hrest with ⟨_,_,_,_,_,_,_,_,_,_,hside⟩
    have hsub : Q (j+1) ⊆ B (2*r) ×ˢ
        Ioo (t+K*(ω j)^(2-p.val)*r^p.val-(ω j)^(2-p.val)*r^p.val)
          (t+K*(ω j)^(2-p.val)*r^p.val) := by
      rw [hclock]
      intro z hz
      refine ⟨lt_trans hz.1 hnextspace,?_,hz.2.2⟩
      linarith only [hz.2.1,hnexttime]
    rcases hside with hlo | hhi
    · refine ⟨m+ε*ω j/2,M,?_,ae_mono (Measure.restrict_mono hsub le_rfl) hlo⟩
      rw [hωsucc,hθeq]
      nlinarith only [hwidth]
    · refine ⟨m,M-ε*ω j/2,?_,ae_mono (Measure.restrict_mono hsub le_rfl) hhi⟩
      rw [hωsucc,hθeq]
      nlinarith only [hwidth]

private theorem exists_homogeneous_small_radius
    (p : PParabolic.Exponent) (K ω0 : ℝ) (hK : 0 < K) (hω0 : 0 < ω0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ R0 : ℝ, 0 < R0 ∧ 8*R0 < ε ∧
      2*(K*ω0^(2-p.val)*R0^p.val) < ε := by
  let A : ℝ := K*ω0^(2-p.val)
  have hA : 0 < A := by
    dsimp [A]
    exact mul_pos hK (Real.rpow_pos_of_pos hω0 _)
  have hpow : Continuous (fun r : ℝ => r^p.val) :=
    Real.continuous_rpow_const p.pos.le
  have hsmallFun : Continuous (fun r : ℝ => max (8*r) (2*A*r^p.val)) := by
    exact (continuous_const.mul continuous_id).max (hpow.const_mul (2*A))
  have hsmallZero : max (8*(0:ℝ)) (2*A*(0:ℝ)^p.val) < ε := by
    rw [Real.zero_rpow p.pos.ne']
    simp only [mul_zero, max_self]
    exact hε
  have hsmall : ∀ᶠ r : ℝ in 𝓝 0, max (8*r) (2*A*r^p.val) < ε :=
    hsmallFun.continuousAt.eventually (gt_mem_nhds hsmallZero)
  obtain ⟨δ, hδ, hδball⟩ := Metric.mem_nhds_iff.mp hsmall
  let R0 : ℝ := δ/2
  have hR0 : 0 < R0 := by dsimp [R0]; linarith
  have hR0ball : R0 ∈ Metric.ball (0:ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hR0]
    dsimp [R0]
    linarith
  have hsmallR := hδball hR0ball
  have hspaceSmall : 8*R0 < ε := (max_lt_iff.mp hsmallR).1
  have htimeSmall : 2*A*R0^p.val < ε := (max_lt_iff.mp hsmallR).2
  refine ⟨R0,hR0,hspaceSmall,?_⟩
  simpa only [A, mul_assoc] using htimeSmall

private theorem starting_cylinder_subset_of_ball {n : ℕ}
    (p : PParabolic.Exponent) (K ω0 : ℝ) (hK : 0 < K) (hω0 : 0 < ω0)
    (U : Set (PParabolic.Space n × ℝ)) (z : PParabolic.Space n × ℝ) (R0 ε : ℝ)
    (hspaceSmall : 8*R0 < ε)
    (htimeSmall : 2*(K*ω0^(2-p.val)*R0^p.val) < ε)
    (hball : Metric.ball z ε ⊆ U) :
    closure {x : PParabolic.Space n | PParabolic.spatialLength (x-z.1) < 8*R0} ×ˢ
      Icc (z.2-2*(K*ω0^(2-p.val)*R0^p.val))
        (z.2+2*(K*ω0^(2-p.val)*R0^p.val)) ⊆ U := by
  let A : ℝ := K*ω0^(2-p.val)
  let H0 : ℝ := A*R0^p.val
  have hA : 0 < A := by
    dsimp [A]
    exact mul_pos hK (Real.rpow_pos_of_pos hω0 _)
  have hcenterContinuous : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength (x-z.1)) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm, Function.comp_apply, Pi.sub_apply, id_eq,
      PParabolic.HilbertVec.ofVecL_apply] using
      ((PParabolic.HilbertVec.ofVecL n).continuous.comp (continuous_id.sub continuous_const)).norm
  have hclosure : closure {x : PParabolic.Space n | PParabolic.spatialLength (x-z.1) < 8*R0} ⊆
      {x | PParabolic.spatialLength (x-z.1) ≤ 8*R0} :=
    closure_minimal (fun x hx => by
      change PParabolic.spatialLength (x-z.1) < 8*R0 at hx
      exact hx.le)
      (isClosed_le hcenterContinuous continuous_const)
  have hQ : closure {x : PParabolic.Space n | PParabolic.spatialLength (x-z.1) < 8*R0} ×ˢ
      Icc (z.2-2*H0) (z.2+2*H0) ⊆ U := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    have hspatial : PParabolic.spatialLength (x-z.1) ≤ 8*R0 := hclosure hx
    have htime : |t-z.2| ≤ 2*H0 := by
      rw [abs_le]
      constructor <;> dsimp [H0, A] at ht ⊢ <;> nlinarith only [ht.1, ht.2]
    have hspaceDist : dist x z.1 < ε := by
      rw [dist_eq_norm]
      have hnorm : ‖x-z.1‖ ≤ PParabolic.spatialLength (x-z.1) := by
        rw [PParabolic.Analysis.spatialLength_eq_norm]
        apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
        intro i
        exact PiLp.norm_apply_le (PParabolic.HilbertVec.ofVec (x-z.1)) i
      exact lt_of_le_of_lt (hnorm.trans hspatial) hspaceSmall
    have htimeDist : dist t z.2 < ε := by
      rw [Real.dist_eq]
      exact lt_of_le_of_lt htime (by nlinarith [htimeSmall])
    have hdist : dist (x,t) z < ε := by
      rw [Prod.dist_eq]
      exact max_lt hspaceDist htimeDist
    exact hball hdist
  simpa only [H0, A] using hQ


private abbrev CenteredHomogeneousOscillationNeighborhoods (n : ℕ) (p : PParabolic.Exponent) : Prop :=
    ∃ θ σ K : ℝ, θ ∈ Ioo 0 1 ∧ σ ∈ Ioo 0 1 ∧ 8*σ < 1 ∧ 0 < K ∧
      θ^(2-p.val)*σ^p.val < 1/2 ∧
      1 < p.val+(2-p.val)*Real.log θ/Real.log σ ∧
    ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
    ∀ (E : Set (PParabolic.Space n × ℝ)), IsCompact E → E ⊆ U →
    ∀ M : ℝ, 0 ≤ M →
    ∃ R0 ω0 : ℝ, 0 < R0 ∧ 0 < ω0 ∧ 2*M ≤ ω0 ∧
    ∀ (u : PParabolic.Space n × ℝ → ℝ), PParabolic.IsWeakSolution p U u →
    (∀ᵐ y ∂volume.restrict U, |u y| ≤ M) →
    ∀ z ∈ E, ∀ j : ℕ,
      let Rj := σ^j*R0
      let ωj := θ^j*ω0
      let Hj := K*ωj^(2-p.val)*Rj^p.val
      let N := {x : PParabolic.Space n | PParabolic.spatialLength (x-z.1) < 8*Rj} ×ˢ
        Ioo (z.2-Hj/2) (z.2+Hj/2)
      closure N ⊆ U ∧ z ∈ N ∧ 0 < volume N ∧
      ∃ l h : ℝ, h-l=ωj ∧
        ∀ᵐ y ∂volume.restrict N, l ≤ u y ∧ u y ≤ h

private theorem singular_fixed_top_intervals {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpLow : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hpHigh : p.val < 2) :
    FixedTopIntervals n p := by
  obtain ⟨K,θ,σ,q,hK,hθ,hσ,h8σ,hdecay,hq,hqgt,hiteration⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_singular_fixed_top_iteration hn p hpLow hpHigh
  refine ⟨K,θ,σ,q,hK,hθ,hσ,h8σ,hdecay,hq,hqgt,?_⟩
  intro R0 ω0 top x0 hR0 hω0
  dsimp only
  intro U hU hQ u G hu hbound j
  obtain ⟨l,h,hwidth,_,hbounds,_,_⟩ := hiteration R0 ω0 top x0 hR0 hω0 U hU hQ u G hu hbound
  exact ⟨l j,h j,hwidth j,hbounds j⟩

private theorem centered_neighborhoods_of_fixed_top_intervals {n : ℕ}
    (p : PParabolic.Exponent) (iteration : FixedTopIntervals n p) :
    CenteredHomogeneousOscillationNeighborhoods n p := by
  obtain ⟨K,θ,σ,q,hK,hθ,hσ,h8σ,hdecay,hq,hqgt,hiteration⟩ := iteration
  have hσlt : σ < 1 := by nlinarith only [h8σ,hσ]
  refine ⟨θ,σ,K,hθ,⟨hσ,hσlt⟩,h8σ,hK,hdecay,?_,?_⟩
  · rw [← hq]; exact hqgt
  intro U hU E hE hEU M hM
  obtain ⟨ρ,hρ,hbuffer⟩ := hE.exists_cthickening_subset_open hU hEU
  let ω0 : ℝ := 2*(M+1)
  have hω0 : 0 < ω0 := by dsimp [ω0]; linarith only [hM]
  have hωM : 2*M ≤ ω0 := by dsimp [ω0]; linarith only
  obtain ⟨R0,hR0,hspaceSmall,htimeSmall⟩ :=
    exists_homogeneous_small_radius p K ω0 hK hω0 ρ hρ
  let R : ℕ → ℝ := fun j => σ^j*R0
  let ω : ℕ → ℝ := fun j => θ^j*ω0
  let H : ℕ → ℝ := fun j => K*(ω j)^(2-p.val)*(R j)^p.val
  have hRpos (j : ℕ) : 0 < R j := mul_pos (pow_pos hσ j) hR0
  have hωpos (j : ℕ) : 0 < ω j := mul_pos (pow_pos hθ.1 j) hω0
  have hHpos (j : ℕ) : 0 < H j :=
    mul_pos (mul_pos hK (Real.rpow_pos_of_pos (hωpos j) _))
      (Real.rpow_pos_of_pos (hRpos j) _)
  have hRle (j : ℕ) : R j ≤ R0 := by
    dsimp [R]
    simpa using mul_le_mul_of_nonneg_right (pow_le_one₀ hσ.le hσlt.le : σ^j ≤ 1) hR0.le
  have hHsucc (j : ℕ) : H (j+1)=H j*(θ^(2-p.val)*σ^p.val) := by
    have hr : R (j+1)=σ*R j := by dsimp [R]; rw [pow_succ]; ring
    have hw : ω (j+1)=θ*ω j := by dsimp [ω]; rw [pow_succ]; ring
    dsimp only [H]
    rw [hr,hw,Real.mul_rpow hθ.1.le (hωpos j).le,Real.mul_rpow hσ.le (hRpos j).le]
    ring
  have hHle (j : ℕ) : H j ≤ H 0 := by
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      rw [hHsucc]
      have hh := mul_lt_mul_of_pos_left hdecay (hHpos j)
      linarith only [hh,hHpos j,ih]
  have hH0 : H 0=K*ω0^(2-p.val)*R0^p.val := by simp only [H,ω,R,pow_zero,one_mul]
  have hmargin (z : PParabolic.Space n × ℝ) (hz : z ∈ E) :
      closure {x : PParabolic.Space n | PParabolic.spatialLength (x-z.1) < 8*R0} ×ˢ
        Icc (z.2-2*H 0) (z.2+2*H 0) ⊆ U := by
    rw [hH0]
    apply starting_cylinder_subset_of_ball p K ω0 hK hω0 U z R0 ρ hspaceSmall htimeSmall
    intro y hy
    apply hbuffer
    exact Metric.mem_cthickening_of_dist_le y z ρ E hz (Metric.mem_ball.mp hy).le
  refine ⟨R0,ω0,hR0,hω0,hωM,?_⟩
  intro u hu hbound z hz j
  obtain ⟨G,hraw⟩ := PParabolic.IsWeakSolution.Internal.exists_raw_homogeneous p U hU u hu
  have hbound0 : ∀ᵐ y ∂volume.restrict U, |u y| ≤ ω0/2 := by
    filter_upwards [hbound] with y hy
    dsimp [ω0]
    linarith only [hy]
  let top := z.2+H j/2
  have hQstart : closure {x : PParabolic.Space n | PParabolic.spatialLength (x-z.1) < 8*R0} ×ˢ
      Icc (top-H 0) top ⊆ U := by
    intro y hy
    apply hmargin z hz
    refine ⟨hy.1,?_,?_⟩ <;> dsimp [top] at * <;>
      linarith only [hy.2.1,hy.2.2,hHle j,hHpos 0,hHpos j]
  obtain ⟨l,h,hwidth,hbounds⟩ := hiteration R0 ω0 top z.1 hR0 hω0 U hU
    (by simpa only [H,ω,R,pow_zero,one_mul,hH0] using hQstart) u G hraw hbound0 j
  let N := {x : PParabolic.Space n | PParabolic.spatialLength (x-z.1) < 8*R j} ×ˢ
    Ioo (z.2-H j/2) (z.2+H j/2)
  have hNcenter : z ∈ N := by
    refine ⟨?_,?_,?_⟩
    · change PParabolic.spatialLength (z.1-z.1) < 8*R j
      simpa [PParabolic.Analysis.spatialLength_eq_norm] using mul_pos (by norm_num : (0:ℝ)<8) (hRpos j)
    · linarith only [hHpos j]
    · linarith only [hHpos j]
  have hcx : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength (x-z.1)) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm,Function.comp_apply,Pi.sub_apply,id_eq,PParabolic.HilbertVec.ofVecL_apply] using
      ((PParabolic.HilbertVec.ofVecL n).continuous.comp (continuous_id.sub continuous_const)).norm
  have hNopen : IsOpen N := (isOpen_lt hcx continuous_const).prod isOpen_Ioo
  have hNclosure : closure N ⊆ U := by
    have ht : z.2-H j/2 < z.2+H j/2 := by linarith only [hHpos j]
    rw [show N={x : PParabolic.Space n | PParabolic.spatialLength (x-z.1)<8*R j} ×ˢ
      Ioo (z.2-H j/2) (z.2+H j/2) from rfl,closure_prod_eq,closure_Ioo ht.ne]
    intro y hy
    apply hmargin z hz
    refine ⟨closure_mono (fun x hx => lt_of_lt_of_le hx
      (mul_le_mul_of_nonneg_left (hRle j) (by norm_num))) hy.1,?_,?_⟩ <;>
      linarith only [hy.2.1,hy.2.2,hHle j,hHpos 0,hHpos j]
  have hNvol : 0 < volume N := pos_iff_ne_zero.mpr
    (hNopen.measure_ne_zero volume ⟨z,hNcenter⟩)
  have htime : top-H j=z.2-H j/2 := by dsimp [top]; ring
  refine ⟨hNclosure,hNcenter,hNvol,l,h,hwidth,?_⟩
  change ∀ᵐ y ∂volume.restrict
    ({x : PParabolic.Space n | PParabolic.spatialLength (x-z.1)<8*R j} ×ˢ Ioo (top-H j) top),
      l≤u y ∧ u y≤h at hbounds
  rw [htime] at hbounds
  exact hbounds

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_centered_homogeneous_oscillation_neighborhoods {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val) :
    ∃ θ σ K : ℝ, θ ∈ Ioo 0 1 ∧ σ ∈ Ioo 0 1 ∧ 8*σ < 1 ∧ 0 < K ∧
      θ^(2-p.val)*σ^p.val < 1/2 ∧
      1 < p.val+(2-p.val)*Real.log θ/Real.log σ ∧
    ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
    ∀ (E : Set (PParabolic.Space n × ℝ)), IsCompact E → E ⊆ U →
    ∀ M : ℝ, 0 ≤ M →
    ∃ R0 ω0 : ℝ, 0 < R0 ∧ 0 < ω0 ∧ 2*M ≤ ω0 ∧
    ∀ (u : PParabolic.Space n × ℝ → ℝ), PParabolic.IsWeakSolution p U u →
    (∀ᵐ y ∂volume.restrict U, |u y| ≤ M) →
    ∀ z ∈ E, ∀ j : ℕ,
      let Rj := σ^j*R0
      let ωj := θ^j*ω0
      let Hj := K*ωj^(2-p.val)*Rj^p.val
      let N := {x : PParabolic.Space n | PParabolic.spatialLength (x-z.1) < 8*Rj} ×ˢ
        Ioo (z.2-Hj/2) (z.2+Hj/2)
      closure N ⊆ U ∧ z ∈ N ∧ 0 < volume N ∧
      ∃ l h : ℝ, h-l=ωj ∧
        ∀ᵐ y ∂volume.restrict N, l ≤ u y ∧ u y ≤ h := by
  rcases hp with hs | hd
  · exact Wiener.LocalEnergy.Weak.centered_neighborhoods_of_fixed_top_intervals p
      (Wiener.LocalEnergy.Weak.singular_fixed_top_intervals hn p hs.1 hs.2)
  · exact Wiener.LocalEnergy.Weak.centered_neighborhoods_of_fixed_top_intervals p
      (Wiener.LocalEnergy.Weak.exists_degenerate_fixed_top_iteration p hd
        (PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_degenerate_good_bottom_oscillation_construction hn p hd))

end Wiener.LocalEnergy.Weak
