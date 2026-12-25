/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Continuity.HomogeneousRegularity.DegenerateIteration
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

@[expose] public def _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.fixedTopIntervals (n : ℕ) (p : PParabolic.Exponent) : Prop :=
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
    PParabolic.Regularity.Internal.LocalEnergy.Weak.fixedTopIntervals n p := by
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


@[expose] public def _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.centeredHomogeneousOscillationNeighborhoods (n : ℕ) (p : PParabolic.Exponent) : Prop :=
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
    PParabolic.Regularity.Internal.LocalEnergy.Weak.fixedTopIntervals n p := by
  obtain ⟨K,θ,σ,q,hK,hθ,hσ,h8σ,hdecay,hq,hqgt,hiteration⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_singular_fixed_top_iteration hn p hpLow hpHigh
  refine ⟨K,θ,σ,q,hK,hθ,hσ,h8σ,hdecay,hq,hqgt,?_⟩
  intro R0 ω0 top x0 hR0 hω0
  dsimp only
  intro U hU hQ u G hu hbound j
  obtain ⟨l,h,hwidth,_,hbounds,_,_⟩ := hiteration R0 ω0 top x0 hR0 hω0 U hU hQ u G hu hbound
  exact ⟨l j,h j,hwidth j,hbounds j⟩

private theorem centered_neighborhoods_of_fixed_top_intervals {n : ℕ}
    (p : PParabolic.Exponent) (iteration : PParabolic.Regularity.Internal.LocalEnergy.Weak.fixedTopIntervals n p) :
    PParabolic.Regularity.Internal.LocalEnergy.Weak.centeredHomogeneousOscillationNeighborhoods n p := by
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

private theorem exists_mem_of_ae_on_open {n : ℕ} (S : Set (PParabolic.Space n × ℝ))
    (hS : IsOpen S) (hne : S.Nonempty) (P Q : PParabolic.Space n × ℝ → Prop)
    (hP : ∀ᵐ z ∂volume.restrict S, P z)
    (hQ : ∀ᵐ z ∂volume.restrict S, Q z) :
    ∃ z, z ∈ S ∧ P z ∧ Q z := by
  have hvol : volume S ≠ 0 := hS.measure_ne_zero volume hne
  have hμ : volume.restrict S ≠ 0 := by
    intro hzero
    apply hvol
    have hUniv := congrArg (fun μ : Measure (PParabolic.Space n × ℝ) => μ univ) hzero
    simpa [Measure.restrict_apply_univ, hS.measurableSet] using hUniv
  have hGood : ∀ᵐ z ∂volume.restrict S, P z ∧ Q z := by
    filter_upwards [hP, hQ] with z hp hq
    exact ⟨hp, hq⟩
  have hnull : volume.restrict S {z | ¬(P z ∧ Q z)} = 0 := ae_iff.mp hGood
  by_contra hnone
  have hSsub : S ⊆ {z | ¬(P z ∧ Q z)} := by
    intro z hzS hPQ
    exact hnone ⟨z, hzS, hPQ.1, hPQ.2⟩
  have hzero : volume S = 0 := by
    apply le_antisymm
    · calc
        volume S = volume.restrict S S := by simp [Measure.restrict_apply, hS.measurableSet]
        _ ≤ volume.restrict S {z | ¬(P z ∧ Q z)} := measure_mono hSsub
        _ = 0 := hnull
    · positivity
  exact hvol hzero

private theorem exists_overlap_interval_values {n : ℕ}
    {u : PParabolic.Space n × ℝ → ℝ} {C D : Set (PParabolic.Space n × ℝ)}
    (hC : IsOpen C) (hD : IsOpen D)
    (hne : ∃ z, z ∈ C ∧ z ∈ D)
    {a b c d : ℝ}
    (hCae : ∀ᵐ z ∂volume.restrict C, a ≤ u z ∧ u z ≤ b)
    (hDae : ∀ᵐ z ∂volume.restrict D, c ≤ u z ∧ u z ≤ d) :
    ∃ z, a ≤ u z ∧ u z ≤ b ∧ c ≤ u z ∧ u z ≤ d := by
  let S := C ∩ D
  have hS : IsOpen S := hC.inter hD
  obtain ⟨z, hzS, hzC, hzD⟩ := exists_mem_of_ae_on_open S hS hne
    (fun z => a ≤ u z ∧ u z ≤ b) (fun z => c ≤ u z ∧ u z ≤ d)
    (ae_mono (Measure.restrict_mono inter_subset_left le_rfl) hCae)
    (ae_mono (Measure.restrict_mono inter_subset_right le_rfl) hDae)
  exact ⟨z, hzC.1, hzC.2, hzD.1, hzD.2⟩

private theorem interval_abs_distance_le {a b x y ω : ℝ}
    (hwidth : b - a = ω) (hx : a ≤ x ∧ x ≤ b) (hy : a ≤ y ∧ y ≤ b) :
    |x-y| ≤ ω := by
  rw [abs_le]
  constructor <;> linarith

private theorem interval_abs_distance_le_two {a b c d x y z ω : ℝ}
    (hab : b-a=ω) (hcd : d-c=ω)
    (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d)
    (hz₁ : a ≤ z ∧ z ≤ b) (hz₂ : c ≤ z ∧ z ≤ d) :
    |x-y| ≤ 2*ω := by
  rw [abs_le]
  constructor <;> linarith


private theorem continuous_representative_of_pointwise_ae_intervals {n : ℕ}
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (C : U → ℕ → Set (PParabolic.Space n × ℝ))
    (hCopen : ∀ y j, IsOpen (C y j))
    (hCcenter : ∀ y j, (y : PParabolic.Space n × ℝ) ∈ C y j)
    (Ω : U → ℕ → ℝ) (hΩ : ∀ y, Tendsto (Ω y) atTop (𝓝 0))
    (u : PParabolic.Space n × ℝ → ℝ)
    (hstage : ∀ y j, ∃ a b : ℝ, b-a=Ω y j ∧
      ∀ᵐ z ∂volume.restrict (C y j), a ≤ u z ∧ u z ≤ b) :
    ∃ W : PParabolic.Space n × ℝ → ℝ, ContinuousOn W U ∧ W =ᵐ[volume.restrict U] u := by
  classical
  choose lo hi hwidth hbounds using hstage
  let mid : U → ℕ → ℝ := fun y j => (lo y j + hi y j)/2
  have hMeet (y z : U) (i j : ℕ)
      (hinter : ∃ x, x ∈ C y i ∧ x ∈ C z j) :
      ∃ x, lo y i ≤ u x ∧ u x ≤ hi y i ∧ lo z j ≤ u x ∧ u x ≤ hi z j := by
    exact exists_overlap_interval_values (hCopen y i) (hCopen z j) hinter
      (hbounds y i) (hbounds z j)
  have hlow_le_high (y : U) (j : ℕ) : lo y j ≤ hi y j := by
    obtain ⟨x, hx⟩ := hMeet y y j j ⟨y, hCcenter y j, hCcenter y j⟩
    exact le_trans hx.1 hx.2.1
  have hmid_mem (y : U) (j : ℕ) :
      lo y j ≤ mid y j ∧ mid y j ≤ hi y j := by
    dsimp [mid]
    constructor <;> linarith [hlow_le_high y j]
  have hmid_dist (y : U) (i j : ℕ) :
      dist (mid y i) (mid y j) ≤ (Ω y i + Ω y j)/2 := by
    obtain ⟨x, hx⟩ := hMeet y y i j ⟨y, hCcenter y i, hCcenter y j⟩
    rw [Real.dist_eq, abs_le]
    constructor <;> dsimp [mid] <;> linarith [hwidth y i, hwidth y j]
  have hCauchy (y : U) : CauchySeq (mid y) := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    have hevent : ∀ᶠ j : ℕ in atTop, Ω y j < ε :=
      (hΩ y).eventually (gt_mem_nhds hε)
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 hevent
    refine ⟨N₀, ?_⟩
    intro j hj
    have hdist := hmid_dist y j N₀
    have hωj := hN₀ j hj
    have hωN := hN₀ N₀ le_rfl
    exact lt_of_le_of_lt hdist (by linarith)
  choose w hw using fun y : U => cauchySeq_tendsto_of_complete (hCauchy y)
  let W : PParabolic.Space n × ℝ → ℝ := fun z => if hz : z ∈ U then w ⟨z, hz⟩ else 0
  have hlow_tend (y : U) : Tendsto (fun j => lo y j) atTop (𝓝 (w y)) := by
    have hbase : Tendsto (fun j => mid y j - Ω y j/2) atTop (𝓝 (w y)) := by
      simpa using (hw y).sub ((hΩ y).div_const 2)
    apply hbase.congr'
    filter_upwards [] with j
    dsimp [mid]
    linarith [hwidth y j]
  have hhigh_tend (y : U) : Tendsto (fun j => hi y j) atTop (𝓝 (w y)) := by
    have hbase : Tendsto (fun j => mid y j + Ω y j/2) atTop (𝓝 (w y)) := by
      simpa using (hw y).add ((hΩ y).div_const 2)
    apply hbase.congr'
    filter_upwards [] with j
    dsimp [mid]
    linarith [hwidth y j]
  have hW_interval_center (y : U) (j : ℕ) :
      lo y j ≤ W y ∧ W y ≤ hi y j := by
    have hlo (k : ℕ) : lo y j ≤ hi y k := by
      obtain ⟨x, hx⟩ := hMeet y y j k ⟨y, hCcenter y j, hCcenter y k⟩
      exact le_trans hx.1 hx.2.2.2
    have hhi (k : ℕ) : lo y k ≤ hi y j := by
      obtain ⟨x, hx⟩ := hMeet y y k j ⟨y, hCcenter y k, hCcenter y j⟩
      exact le_trans hx.1 hx.2.2.2
    constructor
    · simpa [W] using ge_of_tendsto (hhigh_tend y)
        (Eventually.of_forall hlo)
    · simpa [W] using le_of_tendsto (hlow_tend y)
        (Eventually.of_forall hhi)
  have hW_interval_on (y z : U) (j : ℕ)
      (hzC : (z : PParabolic.Space n × ℝ) ∈ C y j) :
      lo y j ≤ W z ∧ W z ≤ hi y j := by
    have hlo (k : ℕ) : lo y j ≤ hi z k := by
      obtain ⟨x, hx⟩ := hMeet y z j k ⟨z, hzC, hCcenter z k⟩
      exact le_trans hx.1 hx.2.2.2
    have hhi (k : ℕ) : lo z k ≤ hi y j := by
      obtain ⟨x, hx⟩ := hMeet y z j k ⟨z, hzC, hCcenter z k⟩
      exact le_trans hx.2.2.1 hx.2.1
    constructor
    · simpa [W] using ge_of_tendsto (hhigh_tend z)
        (Eventually.of_forall hlo)
    · simpa [W] using le_of_tendsto (hlow_tend z)
        (Eventually.of_forall hhi)
  have hWcontinuous : ContinuousOn W U := hU.continuousOn_iff.mpr (by
    intro z hz
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    let y : U := ⟨z,hz⟩
    obtain ⟨j,hj⟩ := ((hΩ y).eventually (gt_mem_nhds hε)).exists
    obtain ⟨δU,hδU,hballU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hz)
    obtain ⟨δC,hδC,hballC⟩ := Metric.mem_nhds_iff.mp
      ((hCopen y j).mem_nhds (hCcenter y j))
    refine ⟨min δU δC,lt_min hδU hδC,?_⟩
    intro z' hdist
    have hz'U : z' ∈ U := hballU (Metric.mem_ball.mpr
      (lt_of_lt_of_le hdist (min_le_left _ _)))
    have hz'C : z' ∈ C y j := hballC (Metric.mem_ball.mpr
      (lt_of_lt_of_le hdist (min_le_right _ _)))
    have hdiff := interval_abs_distance_le (hwidth y j)
      (hW_interval_on y ⟨z',hz'U⟩ j hz'C) (hW_interval_center y j)
    rw [Real.dist_eq]
    exact hdiff.trans_lt hj)
  have hApprox (ε : ℝ) (hε : 0 < ε) :
      ∀ᵐ z ∂volume.restrict U, |W z-u z| < ε := by
    have hsmall (y : U) : ∃ j, Ω y j < ε :=
      ((hΩ y).eventually (gt_mem_nhds hε)).exists
    choose k hk using hsmall
    apply PParabolic.Regularity.Internal.Necessity.ae_restrict_of_open_cover volume U
      (HereditarilyLindelofSpace.isLindelof U) hU.measurableSet
      (fun y : U => C y (k y) ∩ U)
      (fun y => (hCopen y (k y)).inter hU)
      (by intro z hz; exact mem_iUnion.mpr ⟨⟨z,hz⟩,hCcenter ⟨z,hz⟩ (k ⟨z,hz⟩),hz⟩)
      (fun z => |W z-u z| < ε)
    intro y
    have hb : ∀ᵐ z ∂volume.restrict (C y (k y) ∩ U), lo y (k y)≤u z ∧ u z≤hi y (k y) :=
      ae_mono (Measure.restrict_mono inter_subset_left le_rfl) (hbounds y (k y))
    filter_upwards [hb,ae_restrict_mem ((hCopen y (k y)).inter hU).measurableSet] with z hzB hzO
    have hWz := hW_interval_on y ⟨z,hzO.2⟩ (k y) hzO.1
    exact (interval_abs_distance_le (hwidth y (k y)) hWz hzB).trans_lt (hk y)
  have hAll : ∀ᵐ z ∂volume.restrict U, ∀ k : ℕ, |W z-u z| < (1/2:ℝ)^k :=
    ae_all_iff.mpr fun k => hApprox ((1/2:ℝ)^k) (pow_pos (by norm_num) k)
  refine ⟨W,hWcontinuous,?_⟩
  filter_upwards [hAll] with z hz
  have hzero : |W z-u z| ≤ 0 := ge_of_tendsto
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num))
    (Eventually.of_forall fun k => (hz k).le)
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hzero (abs_nonneg _)))

private theorem rawHomogeneous_ae_value {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u V : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn p U u G)
    (hVU : V =ᵐ[volume.restrict U] u) :
    PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn p U V G := by
  refine ⟨?_, ?_⟩
  · refine ⟨h.1.1.congr hVU.symm, h.1.2.1, ?_⟩
    intro D hD hDc a b hab hDU
    have hsub : D ×ˢ Ioo a b ⊆ U := by
      intro z hz
      exact hDU ⟨subset_closure hz.1, ⟨le_of_lt hz.2.1, le_of_lt hz.2.2⟩⟩
    have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b ≤ volume.restrict U := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact Measure.restrict_mono hsub le_rfl
    have hVcyl : V =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b] u := ae_mono hμ hVU
    exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := (h.1.2.2 D hD hDc a b hab hDU)) hVcyl.symm EventuallyEq.rfl)
  · intro φ
    have hEq : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V G φ.val =ᵐ[volume.restrict U]
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val := by
      filter_upwards [hVU] with z hz
      simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand]
      rw [hz]
    refine ⟨(h.2 φ).1.congr hEq.symm, ?_⟩
    rw [integral_congr_ae hEq]
    exact (h.2 φ).2


private theorem continuous_ae_mem_interval {n : ℕ}
    (N : Set (PParabolic.Space n × ℝ)) (hN : IsOpen N)
    (C : Set (PParabolic.Space n × ℝ)) (hC : IsOpen C) (y : PParabolic.Space n × ℝ)
    (hyN : y ∈ N) (hyC : y ∈ C)
    (W u : PParabolic.Space n × ℝ → ℝ) (hW : ContinuousOn W N)
    (hWAe : W =ᵐ[volume.restrict N] u) {a b : ℝ}
    (hbound : ∀ᵐ z ∂volume.restrict C, a≤u z ∧ u z≤b) :
    a≤W y ∧ W y≤b := by
  have hWcont : ContinuousAt W y := hN.continuousOn_iff.mp hW hyN
  constructor
  · by_contra h
    have hylt : W y<a := lt_of_not_ge h
    let ε := (a-W y)/2
    have hε : 0<ε := by dsimp [ε]; linarith
    obtain ⟨δ,hδ,hball⟩ := Metric.continuousAt_iff.mp hWcont ε hε
    let S := C ∩ (N ∩ Metric.ball y δ)
    have hSopen : IsOpen S := hC.inter (hN.inter Metric.isOpen_ball)
    have hyS : y∈S := ⟨hyC,hyN,Metric.mem_ball_self hδ⟩
    have hSbound : ∀ᵐ z ∂volume.restrict S, a≤u z ∧ u z≤b :=
      ae_mono (Measure.restrict_mono (by intro z hz; exact hz.1) le_rfl) hbound
    have hSAe : ∀ᵐ z ∂volume.restrict S, W z=u z :=
      ae_mono (Measure.restrict_mono (by intro z hz; exact hz.2.1) le_rfl) hWAe
    obtain ⟨z,hzS,hzB,hzEq⟩ := exists_mem_of_ae_on_open S hSopen ⟨y,hyS⟩
      (fun z => a≤u z ∧ u z≤b) (fun z => W z=u z) hSbound hSAe
    have hclose := hball (Metric.mem_ball.mp hzS.2.2)
    rw [Real.dist_eq] at hclose
    rw [← hzEq] at hzB
    dsimp [ε] at hclose
    rw [abs_lt] at hclose
    linarith
  · by_contra h
    have hygt : b<W y := lt_of_not_ge h
    let ε := (W y-b)/2
    have hε : 0<ε := by dsimp [ε]; linarith
    obtain ⟨δ,hδ,hball⟩ := Metric.continuousAt_iff.mp hWcont ε hε
    let S := C ∩ (N ∩ Metric.ball y δ)
    have hSopen : IsOpen S := hC.inter (hN.inter Metric.isOpen_ball)
    have hyS : y∈S := ⟨hyC,hyN,Metric.mem_ball_self hδ⟩
    have hSbound : ∀ᵐ z ∂volume.restrict S, a≤u z ∧ u z≤b :=
      ae_mono (Measure.restrict_mono (by intro z hz; exact hz.1) le_rfl) hbound
    have hSAe : ∀ᵐ z ∂volume.restrict S, W z=u z :=
      ae_mono (Measure.restrict_mono (by intro z hz; exact hz.2.1) le_rfl) hWAe
    obtain ⟨z,hzS,hzB,hzEq⟩ := exists_mem_of_ae_on_open S hSopen ⟨y,hyS⟩
      (fun z => a≤u z ∧ u z≤b) (fun z => W z=u z) hSbound hSAe
    have hclose := hball (Metric.mem_ball.mp hzS.2.2)
    rw [Real.dist_eq] at hclose
    rw [← hzEq] at hzB
    dsimp [ε] at hclose
    rw [abs_lt] at hclose
    linarith


private theorem raw_homogeneous_is_weak_solution {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn p U u G) : PParabolic.IsWeakSolution p U u := by
  refine ⟨h.1.localBochnerSobolev,G,h.1.coherent,?_⟩
  intro φ
  exact (h.2 φ).2

private theorem raw_homogeneous_restrict {n : ℕ} {p : PParabolic.Exponent}
    {U V : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn p U u G) (hVU : V ⊆ U) : PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn p V u G := by
  refine ⟨⟨h.1.1.mono_measure (Measure.restrict_mono hVU le_rfl),
    h.1.2.1.mono_measure (Measure.restrict_mono hVU le_rfl),?_⟩,?_⟩
  · intro D hD hc a b hab hDV
    exact h.1.2.2 D hD hc a b hab (hDV.trans hVU)
  · intro φ
    exact raw_homogeneous_equation_restrict h hVU φ

private theorem bounded_continuous_representative_of_centered {n : ℕ}
    (p : PParabolic.Exponent) (centered : PParabolic.Regularity.Internal.LocalEnergy.Weak.centeredHomogeneousOscillationNeighborhoods n p)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ) (hu : PParabolic.IsWeakSolution p U u)
    (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ᵐ z ∂volume.restrict U, |u z| ≤ M) :
    ∃ V : PParabolic.Space n × ℝ → ℝ, V =ᵐ[volume.restrict U] u ∧ PParabolic.IsPParabolic p U V := by
  obtain ⟨θ,σ,K,hθ,hσ,h8σ,hK,hdecay,hq,hcentered⟩ := centered
  have hstart (y : U) : ∃ R0 ω0 : ℝ, 0<R0 ∧ 0<ω0 ∧ 2*M≤ω0 ∧
      ∀ j : ℕ,
        let Rj := σ^j*R0
        let ωj := θ^j*ω0
        let Hj := K*ωj^(2-p.val)*Rj^p.val
        let N := {x : PParabolic.Space n | PParabolic.spatialLength (x-y.1.1)<8*Rj} ×ˢ
          Ioo (y.1.2-Hj/2) (y.1.2+Hj/2)
        closure N ⊆ U ∧ y.1 ∈ N ∧ 0<volume N ∧
          ∃ a b : ℝ, b-a=ωj ∧ ∀ᵐ z ∂volume.restrict N, a≤u z ∧ u z≤b := by
    obtain ⟨R0,ω0,hR0,hω0,hMω,hAll⟩ := hcentered U hU {y.1} isCompact_singleton
      (singleton_subset_iff.mpr y.2) M hM0
    exact ⟨R0,ω0,hR0,hω0,hMω,fun j => hAll u hu hM y.1 (mem_singleton _) j⟩
  choose R0 ω0 hR0 hω0 hMω hstage using hstart
  let C : U → ℕ → Set (PParabolic.Space n × ℝ) := fun y j =>
    {x : PParabolic.Space n | PParabolic.spatialLength (x-y.1.1)<8*(σ^j*R0 y)} ×ˢ
      Ioo (y.1.2-K*(θ^j*ω0 y)^(2-p.val)*(σ^j*R0 y)^p.val/2)
        (y.1.2+K*(θ^j*ω0 y)^(2-p.val)*(σ^j*R0 y)^p.val/2)
  let Ω : U → ℕ → ℝ := fun y j => θ^j*ω0 y
  have hΩ (y : U) : Tendsto (Ω y) atTop (𝓝 0) := by
    dsimp [Ω]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ.1.le hθ.2).mul_const (ω0 y)
  have hCopen (y : U) (j : ℕ) : IsOpen (C y j) := by
    have hc : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength (x-y.1.1)) := by
      simpa only [PParabolic.Analysis.spatialLength_eq_norm,Function.comp_apply,Pi.sub_apply,id_eq,PParabolic.HilbertVec.ofVecL_apply] using
        ((PParabolic.HilbertVec.ofVecL n).continuous.comp (continuous_id.sub continuous_const)).norm
    exact (isOpen_lt hc continuous_const).prod isOpen_Ioo
  obtain ⟨V,hVcont,hVAe⟩ := continuous_representative_of_pointwise_ae_intervals U hU C hCopen
    (fun y j => (hstage y j).2.1) Ω hΩ u (fun y j => (hstage y j).2.2.2)
  obtain ⟨G,hraw⟩ := PParabolic.IsWeakSolution.Internal.exists_raw_homogeneous p U hU u hu
  exact ⟨V,hVAe,hVcont,raw_homogeneous_is_weak_solution (rawHomogeneous_ae_value hraw hVAe)⟩

private theorem common_modulus_of_centered {n : ℕ}
    (p : PParabolic.Exponent) (centered : PParabolic.Regularity.Internal.LocalEnergy.Weak.centeredHomogeneousOscillationNeighborhoods n p)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (E : Set (PParabolic.Space n × ℝ)) (hE : IsCompact E) (hEU : E ⊆ U)
    (M : ℝ) (hM0 : 0 ≤ M) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0<δ ∧ ∀ (u V : PParabolic.Space n × ℝ → ℝ), PParabolic.IsWeakSolution p U u →
      (∀ᵐ z ∂volume.restrict U, |u z|≤M) → ContinuousOn V U →
      V =ᵐ[volume.restrict U] u →
      ∀ z ∈ E, ∀ w ∈ E, dist z w<δ → |V z-V w|<ε := by
  obtain ⟨θ,σ,K,hθ,hσ,h8σ,hK,hdecay,hq,hcentered⟩ := centered
  obtain ⟨R0,ω0,hR0,hω0,hMω,hAll⟩ := hcentered U hU E hE hEU M hM0
  let Ω : ℕ → ℝ := fun j => θ^j*ω0
  have hΩ : Tendsto Ω atTop (𝓝 0) := by
    dsimp [Ω]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ.1.le hθ.2).mul_const ω0
  obtain ⟨j,hΩj⟩ := (hΩ.eventually (gt_mem_nhds hε)).exists
  let R : ℕ → ℝ := fun k => σ^k*R0
  let H : ℕ → ℝ := fun k => K*(θ^k*ω0)^(2-p.val)*(σ^k*R0)^p.val
  let C : E → ℕ → Set (PParabolic.Space n × ℝ) := fun y k =>
    {x : PParabolic.Space n | PParabolic.spatialLength (x-y.1.1)<8*R k} ×ˢ
      Ioo (y.1.2-H k/2) (y.1.2+H k/2)
  let Cnorm : ℝ := ‖PParabolic.HilbertVec.ofVecL n‖
  have hCnorm : 0≤Cnorm := norm_nonneg _
  have hRpos (k : ℕ) : 0<R k := mul_pos (pow_pos hσ.1 k) hR0
  have hHpos (k : ℕ) : 0<H k := mul_pos (mul_pos hK
    (Real.rpow_pos_of_pos (mul_pos (pow_pos hθ.1 k) hω0) _))
      (Real.rpow_pos_of_pos (hRpos k) _)
  have hCopen (y : E) (k : ℕ) : IsOpen (C y k) := by
    have hc : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength (x-y.1.1)) := by
      simpa only [PParabolic.Analysis.spatialLength_eq_norm,Function.comp_apply,Pi.sub_apply,id_eq,PParabolic.HilbertVec.ofVecL_apply] using
        ((PParabolic.HilbertVec.ofVecL n).continuous.comp (continuous_id.sub continuous_const)).norm
    exact (isOpen_lt hc continuous_const).prod isOpen_Ioo
  let δ : ℝ := min (4*R j/(Cnorm+1)) (H j/2)
  have hδ : 0<δ := by
    dsimp [δ]
    exact lt_min (div_pos (by nlinarith only [hRpos j]) (by linarith only [hCnorm]))
      (half_pos (hHpos j))
  have hδspace : δ≤4*R j/(Cnorm+1) := min_le_left _ _
  have hδtime : δ≤H j/2 := min_le_right _ _
  have hratio : Cnorm/(Cnorm+1)<1 := by
    rw [div_lt_iff₀ (by linarith only [hCnorm] : 0<Cnorm+1)]
    linarith only
  refine ⟨δ,hδ,?_⟩
  intro u V hu hM hVcont hVAe z hz w hw hdist
  let y : E := ⟨z,hz⟩
  obtain ⟨hCsub,hCcenter,hCvol,a,b,hab,hbounds⟩ := hAll u hu hM z hz j
  have hdz : dist w z<δ := by simpa only [dist_comm] using hdist
  have hspatialNorm : PParabolic.spatialLength (w.1-z.1)≤Cnorm*dist w.1 z.1 := by
    rw [PParabolic.Analysis.spatialLength_eq_norm]
    exact (PParabolic.HilbertVec.ofVecL n).le_opNorm (w.1-z.1)
  have hspatialDist : dist w.1 z.1≤dist w z := by rw [Prod.dist_eq]; exact le_max_left _ _
  have hspatial : PParabolic.spatialLength (w.1-z.1)<8*R j := by
    have hprod : dist w z<4*R j/(Cnorm+1) := hdz.trans_le hδspace
    have hCprod : Cnorm*dist w z≤Cnorm*(4*R j/(Cnorm+1)) :=
      mul_le_mul_of_nonneg_left hprod.le hCnorm
    have hupper : Cnorm*(4*R j/(Cnorm+1))<4*R j := by
      calc
        Cnorm*(4*R j/(Cnorm+1))=(4*R j)*(Cnorm/(Cnorm+1)) := by ring
        _ < (4*R j)*1 := mul_lt_mul_of_pos_left hratio (by nlinarith only [hRpos j])
        _ = 4*R j := by ring
    have hh := (hspatialNorm.trans (mul_le_mul_of_nonneg_left hspatialDist hCnorm)).trans hCprod
    exact hh.trans_lt (hupper.trans_le (by nlinarith only [hRpos j]))
  have htimeDist : dist w.2 z.2≤dist w z := by rw [Prod.dist_eq]; exact le_max_right _ _
  have htime : |w.2-z.2|<H j/2 := by
    rw [← Real.dist_eq]
    exact htimeDist.trans_lt (hdz.trans_le hδtime)
  have hwC : w ∈ C y j := by
    refine ⟨hspatial,?_,?_⟩ <;> have hh := abs_lt.mp htime <;> linarith only [hh.1,hh.2]
  have hVz := continuous_ae_mem_interval U hU (C y j) (hCopen y j)
    z (hEU hz) hCcenter V u hVcont hVAe hbounds
  have hVw := continuous_ae_mem_interval U hU (C y j) (hCopen y j)
    w (hEU hw) hwC V u hVcont hVAe hbounds
  exact (interval_abs_distance_le hab hVz hVw).trans_lt hΩj

private theorem locally_bounded_continuous_representative_of_centered {n : ℕ}
    (p : PParabolic.Exponent) (centered : PParabolic.Regularity.Internal.LocalEnergy.Weak.centeredHomogeneousOscillationNeighborhoods n p)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ) (hu : PParabolic.IsWeakSolution p U u)
    (localBound : ∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
      ∃ M : ℝ, 0≤M ∧ ∀ᵐ z ∂volume.restrict E, |u z|≤M) :
    ∃ V : PParabolic.Space n × ℝ → ℝ, V =ᵐ[volume.restrict U] u ∧ PParabolic.IsPParabolic p U V := by
  obtain ⟨θ,σ,K,hθ,hσ,h8σ,hK,hdecay,hq,hcentered⟩ := centered
  obtain ⟨G,hraw⟩ := PParabolic.IsWeakSolution.Internal.exists_raw_homogeneous p U hU u hu
  have hstart (y : U) : ∃ R0 ω0 : ℝ, 0<R0 ∧ 0<ω0 ∧
      ∀ j : ℕ,
        let Rj := σ^j*R0
        let ωj := θ^j*ω0
        let Hj := K*ωj^(2-p.val)*Rj^p.val
        let N := {x : PParabolic.Space n | PParabolic.spatialLength (x-y.1.1)<8*Rj} ×ˢ
          Ioo (y.1.2-Hj/2) (y.1.2+Hj/2)
        closure N ⊆ U ∧ y.1 ∈ N ∧ 0<volume N ∧
          ∃ a b : ℝ, b-a=ωj ∧ ∀ᵐ z ∂volume.restrict N, a≤u z ∧ u z≤b := by
    obtain ⟨ρ,hρ,hball⟩ := Metric.isOpen_iff.mp hU y.1 y.2
    let V := Metric.ball y.1 (ρ/2)
    have hVopen : IsOpen V := Metric.isOpen_ball
    have hVc : IsCompact (closure V) := (isCompact_closedBall y.1 (ρ/2)).of_isClosed_subset
      isClosed_closure Metric.closure_ball_subset_closedBall
    have hVclU : closure V ⊆ U := by
      intro z hz
      apply hball
      apply Metric.mem_ball.mpr
      have hh := Metric.mem_closedBall.mp (Metric.closure_ball_subset_closedBall hz)
      exact hh.trans_lt (by linarith only [hρ])
    have hVU : V ⊆ U := subset_closure.trans hVclU
    have hyV : y.1 ∈ V := Metric.mem_ball_self (half_pos hρ)
    obtain ⟨M,hM0,hM⟩ := localBound (closure V) hVc hVclU
    have hboundV : ∀ᵐ z ∂volume.restrict V, |u z|≤M :=
      ae_mono (Measure.restrict_mono subset_closure le_rfl) hM
    obtain ⟨R0,ω0,hR0,hω0,hMω,hAll⟩ := hcentered V hVopen {y.1} isCompact_singleton
      (singleton_subset_iff.mpr hyV) M hM0
    have hweakV : PParabolic.IsWeakSolution p V u :=
      raw_homogeneous_is_weak_solution (raw_homogeneous_restrict hraw hVU)
    refine ⟨R0,ω0,hR0,hω0,?_⟩
    intro j
    obtain ⟨hc,hy,hvol,hi⟩ := hAll u hweakV hboundV y.1 (mem_singleton _) j
    exact ⟨hc.trans hVU,hy,hvol,hi⟩
  choose R0 ω0 hR0 hω0 hstage using hstart
  let C : U → ℕ → Set (PParabolic.Space n × ℝ) := fun y j =>
    {x : PParabolic.Space n | PParabolic.spatialLength (x-y.1.1)<8*(σ^j*R0 y)} ×ˢ
      Ioo (y.1.2-K*(θ^j*ω0 y)^(2-p.val)*(σ^j*R0 y)^p.val/2)
        (y.1.2+K*(θ^j*ω0 y)^(2-p.val)*(σ^j*R0 y)^p.val/2)
  let Ω : U → ℕ → ℝ := fun y j => θ^j*ω0 y
  have hΩ (y : U) : Tendsto (Ω y) atTop (𝓝 0) := by
    dsimp [Ω]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ.1.le hθ.2).mul_const (ω0 y)
  have hCopen (y : U) (j : ℕ) : IsOpen (C y j) := by
    have hc : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength (x-y.1.1)) := by
      simpa only [PParabolic.Analysis.spatialLength_eq_norm,Function.comp_apply,Pi.sub_apply,id_eq,PParabolic.HilbertVec.ofVecL_apply] using
        ((PParabolic.HilbertVec.ofVecL n).continuous.comp (continuous_id.sub continuous_const)).norm
    exact (isOpen_lt hc continuous_const).prod isOpen_Ioo
  obtain ⟨V,hVcont,hVAe⟩ := continuous_representative_of_pointwise_ae_intervals U hU C hCopen
    (fun y j => (hstage y j).2.1) Ω hΩ u (fun y j => (hstage y j).2.2.2)
  exact ⟨V,hVAe,hVcont,raw_homogeneous_is_weak_solution (rawHomogeneous_ae_value hraw hVAe)⟩

private theorem exists_compact_open_neighborhood {n : ℕ}
    (U E : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (hE : IsCompact E) (hEU : E ⊆ U) :
    ∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧ IsCompact (closure V) ∧ closure V ⊆ U ∧ E ⊆ V := by
  obtain ⟨ρ,hρ,hbuffer⟩ := hE.exists_cthickening_subset_open hU hEU
  let V := Metric.thickening (ρ/2) E
  have hcl : closure V ⊆ Metric.cthickening (ρ/2) E :=
    Metric.closure_thickening_subset_cthickening _ _
  refine ⟨V,Metric.isOpen_thickening,
    hE.cthickening.of_isClosed_subset isClosed_closure hcl,?_,?_⟩
  · exact hcl.trans ((Metric.cthickening_mono (half_le_self hρ.le) _).trans hbuffer)
  · exact Metric.self_subset_thickening (half_pos hρ) E

/-! A diagonal subsequence on an exhaustion by compact subsets. -/
private theorem compact_exhaustion {n : ℕ}
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) :
    ∃ K : ℕ → Set (PParabolic.Space n × ℝ),
      (∀ m, IsCompact (K m)) ∧ (∀ m, K m ⊆ U) ∧
      (∀ E, IsCompact E → E ⊆ U → ∃ m, E ⊆ K m) := by
  let d : PParabolic.Space n × ℝ → ℝ := fun z => if U = univ then 1 else Metric.infDist z Uᶜ
  let K : ℕ → Set (PParabolic.Space n × ℝ) := fun m =>
    Metric.closedBall 0 ((m:ℝ)+1) ∩ {z | 1/((m:ℝ)+1) ≤ d z}
  have hd : Continuous d := by
    dsimp [d]
    split_ifs with h
    · exact continuous_const
    · exact Metric.continuous_infDist_pt _
  refine ⟨K, ?_, ?_, ?_⟩
  · intro m
    have hc : IsClosed (K m) := by
      dsimp [K]
      exact IsClosed.inter Metric.isClosed_closedBall (isClosed_le continuous_const hd)
    exact (isCompact_closedBall (0 : PParabolic.Space n × ℝ) ((m:ℝ)+1)).of_isClosed_subset
      hc inter_subset_left
  · intro m z hz
    by_cases htop : U = univ
    · simp [htop]
    · by_contra hzU
      have hzC : z ∈ Uᶜ := by simpa only [mem_compl_iff] using hzU
      have hzero : Metric.infDist z Uᶜ = 0 := Metric.infDist_zero_of_mem hzC
      have hpos : 0 < 1/((m:ℝ)+1) := by positivity
      have hzmargin : 1/((m:ℝ)+1) ≤ 0 := by simpa [d, htop, hzero] using hz.2
      exact (not_le_of_gt hpos) hzmargin
  · intro E hE hEU
    obtain ⟨R,hER⟩ := (Metric.isBounded_iff_subset_closedBall (0 : PParabolic.Space n × ℝ)).mp hE.isBounded
    let B := max R 0
    have hmargin : ∃ ρ : ℝ, 0 < ρ ∧ ∀ z ∈ E, ρ ≤ d z := by
      by_cases htop : U = univ
      · refine ⟨1, by norm_num, ?_⟩
        intro z hz
        simp [d, htop]
      · have hcomplement : Uᶜ.Nonempty := by
          by_contra hne
          apply htop
          ext z
          by_cases hz : z ∈ U
          · simp [hz]
          · exact False.elim (hne ⟨z, by simpa only [mem_compl_iff] using hz⟩)
        obtain ⟨ρ,hρ,hbuffer⟩ := hE.exists_cthickening_subset_open hU hEU
        refine ⟨ρ,hρ,?_⟩
        intro z hz
        dsimp [d]
        rw [if_neg htop]
        apply (Metric.le_infDist hcomplement).2
        intro y hy
        by_contra hdist
        have hdist' : dist z y < ρ := lt_of_not_ge hdist
        have hyThick : y ∈ Metric.cthickening ρ E := by
          apply Metric.mem_cthickening_of_dist_le y z ρ E hz
          simpa only [dist_comm] using hdist'.le
        exact hy (hbuffer hyThick)
    obtain ⟨ρ,hρ,hmargin⟩ := hmargin
    obtain ⟨m,hm⟩ := exists_nat_gt (max B (1/ρ))
    have hmB : B < (m:ℝ) := lt_of_le_of_lt (le_max_left _ _) hm
    have hmρ : 1/((m:ℝ)+1) < ρ := by
      apply (div_lt_iff₀ (by positivity : 0 < (m:ℝ)+1)).2
      have hmInv : 1/ρ < (m:ℝ) := lt_of_le_of_lt (le_max_right _ _) hm
      rw [div_lt_iff₀ hρ] at hmInv
      nlinarith
    refine ⟨m, ?_⟩
    intro z hz
    have hzR : dist z 0 ≤ R := Metric.mem_closedBall.mp (hER hz)
    have hRB : R ≤ (m:ℝ)+1 := by
      have hRleB : R ≤ B := le_max_left _ _
      linarith [hmB,hRleB]
    have hzball : z ∈ Metric.closedBall 0 ((m:ℝ)+1) := by
      apply Metric.mem_closedBall.mpr
      exact hzR.trans hRB
    have hzmargin : 1/((m:ℝ)+1) ≤ d z := by
      by_cases htop : U = univ
      ·
        have hmLarge : (1:ℝ) ≤ (m:ℝ)+1 := by
          exact_mod_cast (show (1:ℕ) ≤ m+1 by omega)
        simpa [d, htop] using
          (div_le_one (by positivity : 0 < (m:ℝ)+1)).2 hmLarge
      · have hmρ' : 1/((m:ℝ)+1) ≤ ρ := hmρ.le
        simpa [d, htop] using hmρ'.trans (hmargin z hz)
    exact ⟨hzball,hzmargin⟩

private theorem equicontinuous_on_compact {n : ℕ}
    (K : Set (PParabolic.Space n × ℝ)) (v : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hmod : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ j, ∀ z ∈ K, ∀ w ∈ K, dist z w < δ → |v j z-v j w| < ε) :
    Equicontinuous (fun j (z : K) => v j z.1) := by
  intro x
  unfold EquicontinuousAt
  intro W hW
  obtain ⟨ε,hε,hWs⟩ := Metric.uniformity_basis_dist.mem_iff.mp hW
  obtain ⟨δ,hδ,hδmod⟩ := hmod ε hε
  apply (Metric.eventually_nhds_iff_ball).2
  refine ⟨δ,hδ,?_⟩
  intro y hy j
  apply hWs
  have hdist : dist (x.1 : PParabolic.Space n × ℝ) (y.1 : PParabolic.Space n × ℝ) < δ := by
    have hy' : dist y x < δ := Metric.mem_ball.mp hy
    change dist (y.1 : PParabolic.Space n × ℝ) (x.1 : PParabolic.Space n × ℝ) < δ at hy'
    simpa only [dist_comm] using hy'
  have hvdist := hδmod j x.1 x.2 y.1 y.2 hdist
  change dist (v j x.1) (v j y.1) < ε
  simpa only [Real.dist_eq] using hvdist

private structure CompactStage {n : ℕ} (K : ℕ → Set (PParabolic.Space n × ℝ))
    (v : ℕ → PParabolic.Space n × ℝ → ℝ) (m : ℕ) where
  indices : ℕ → ℕ
  limit : K m → ℝ
  strict : StrictMono indices
  continuous : Continuous limit
  converges : TendstoUniformly (fun j z => v (indices j) z.1) limit atTop

private theorem compact_stage_select {n : ℕ}
    (U : Set (PParabolic.Space n × ℝ)) (K : ℕ → Set (PParabolic.Space n × ℝ))
    (v : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hcompact : ∀ m, IsCompact (K m)) (hsubset : ∀ m, K m ⊆ U)
    (hcont : ∀ j, ContinuousOn (v j) U)
    (hbound : ∀ m, ∃ C : ℝ, ∀ j z, z ∈ K m → |v j z| ≤ C)
    (hequi : ∀ m, Equicontinuous (fun j (z : K m) => v j z.1))
    (m : ℕ) (s : ℕ → ℕ) :
    ∃ (t : ℕ → ℕ) (g : K m → ℝ), StrictMono t ∧ Continuous g ∧
      TendstoUniformly (fun j (z : K m) => v (s (t j)) z.1) g atTop := by
  have hKspace : CompactSpace (K m) := isCompact_iff_compactSpace.mp (hcompact m)
  let F : ℕ → K m → ℝ := fun j z => v (s j) z.1
  have hFcont : ∀ j, Continuous (F j) := by
    intro j
    apply continuousOn_univ.mp
    exact (hcont (s j)).comp continuous_subtype_val.continuousOn
      (fun z hz => hsubset m z.2)
  have hFequi : Equicontinuous F := by
    intro x
    unfold EquicontinuousAt
    intro W hW
    have h := hequi m x W hW
    filter_upwards [h] with y hy
    intro j
    exact hy (s j)
  obtain ⟨C,hC⟩ := hbound m
  have hFbound : ∃ C : ℝ, ∀ j z, |F j z|≤C := by
    refine ⟨C,?_⟩
    intro j z
    exact hC (s j) z.1 z.2
  obtain ⟨g,t,hg,ht,hlim⟩ :=
    @PParabolic.FunctionSpaces.Internal.exists_uniformly_convergent_subsequence (K m)
      (inferInstance : MetricSpace (K m)) hKspace F hFcont hFequi hFbound
  exact ⟨t,g,ht,hg,by simpa [F] using hlim⟩

private structure CompactStageExtension {n : ℕ}
    (K : ℕ → Set (PParabolic.Space n × ℝ)) (v : ℕ → PParabolic.Space n × ℝ → ℝ)
    (m : ℕ) (prev : CompactStage K v m) where
  selector : ℕ → ℕ
  next : CompactStage K v (m+1)
  selectorStrict : StrictMono selector
  indicesEq : next.indices = prev.indices ∘ selector

private theorem compact_stage_extend {n : ℕ}
    (U : Set (PParabolic.Space n × ℝ)) (K : ℕ → Set (PParabolic.Space n × ℝ))
    (v : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hcompact : ∀ m, IsCompact (K m)) (hsubset : ∀ m, K m ⊆ U)
    (hcont : ∀ j, ContinuousOn (v j) U)
    (hbound : ∀ m, ∃ C : ℝ, ∀ j z, z ∈ K m → |v j z| ≤ C)
    (hequi : ∀ m, Equicontinuous (fun j (z : K m) => v j z.1))
    (m : ℕ) (prev : CompactStage K v m) :
    Nonempty (CompactStageExtension K v m prev) := by
  obtain ⟨t,g,ht,hg,hlim⟩ :=
    compact_stage_select U K v hcompact hsubset hcont hbound hequi
      (m+1) prev.indices
  refine ⟨⟨t,⟨prev.indices ∘ t,g,prev.strict.comp ht,hg,?_⟩,ht,rfl⟩⟩
  simpa only [Function.comp_apply] using hlim

private noncomputable def compact_stage_extension {n : ℕ}
    (U : Set (PParabolic.Space n × ℝ)) (K : ℕ → Set (PParabolic.Space n × ℝ))
    (v : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hcompact : ∀ m, IsCompact (K m)) (hsubset : ∀ m, K m ⊆ U)
    (hcont : ∀ j, ContinuousOn (v j) U)
    (hbound : ∀ m, ∃ C : ℝ, ∀ j z, z ∈ K m → |v j z| ≤ C)
    (hequi : ∀ m, Equicontinuous (fun j (z : K m) => v j z.1))
    (m : ℕ) (prev : CompactStage K v m) :
    CompactStageExtension K v m prev :=
  Classical.choice (compact_stage_extend U K v hcompact hsubset hcont hbound hequi m prev)

private structure CompactChainState {n : ℕ}
    (K : ℕ → Set (PParabolic.Space n × ℝ)) (v : ℕ → PParabolic.Space n × ℝ → ℝ) (m : ℕ) where
  stage : CompactStage K v m
  selector : ℕ → ℕ
  selectorStrict : StrictMono selector

private noncomputable def compact_chain {n : ℕ}
    (U : Set (PParabolic.Space n × ℝ)) (K : ℕ → Set (PParabolic.Space n × ℝ))
    (v : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hcompact : ∀ m, IsCompact (K m)) (hsubset : ∀ m, K m ⊆ U)
    (hcont : ∀ j, ContinuousOn (v j) U)
    (hbound : ∀ m, ∃ C : ℝ, ∀ j z, z ∈ K m → |v j z| ≤ C)
    (hequi : ∀ m, Equicontinuous (fun j (z : K m) => v j z.1))
    (base : CompactStage K v 0) :
    (m : ℕ) → CompactChainState K v m :=
  Nat.rec ⟨base,id,strictMono_id⟩ (fun m prev =>
    let e := compact_stage_extension U K v hcompact hsubset hcont hbound hequi
      m prev.stage
    ⟨e.next,e.selector,e.selectorStrict⟩)

private theorem compact_chain_step {n : ℕ}
    (U : Set (PParabolic.Space n × ℝ)) (K : ℕ → Set (PParabolic.Space n × ℝ))
    (v : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hcompact : ∀ m, IsCompact (K m)) (hsubset : ∀ m, K m ⊆ U)
    (hcont : ∀ j, ContinuousOn (v j) U)
    (hbound : ∀ m, ∃ C : ℝ, ∀ j z, z ∈ K m → |v j z| ≤ C)
    (hequi : ∀ m, Equicontinuous (fun j (z : K m) => v j z.1))
    (base : CompactStage K v 0)
    (m : ℕ) :
    (compact_chain U K v hcompact hsubset hcont hbound hequi base (m+1)).stage.indices =
      (compact_chain U K v hcompact hsubset hcont hbound hequi base m).stage.indices ∘
        (compact_chain U K v hcompact hsubset hcont hbound hequi base (m+1)).selector := by
  change (compact_stage_extension U K v hcompact hsubset hcont hbound hequi m
      (compact_chain U K v hcompact hsubset hcont hbound hequi base m).stage).next.indices =
    (compact_chain U K v hcompact hsubset hcont hbound hequi base m).stage.indices ∘
      (compact_stage_extension U K v hcompact hsubset hcont hbound hequi m
        (compact_chain U K v hcompact hsubset hcont hbound hequi base m).stage).selector
  exact (compact_stage_extension U K v hcompact hsubset hcont hbound hequi m
    (compact_chain U K v hcompact hsubset hcont hbound hequi base m).stage).indicesEq

private theorem locally_uniform_precompact_of_local_modulus {n : ℕ}
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (v : ℕ → PParabolic.Space n × ℝ → ℝ) (hVcont : ∀ j, ContinuousOn (v j) U)
    (hbound : ∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
      ∃ M : ℝ, ∀ j, ∀ z ∈ E, |v j z|≤M)
    (hmod : ∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
      ∀ ε : ℝ, 0<ε → ∃ δ : ℝ, 0<δ ∧
        ∀ j, ∀ z ∈ E, ∀ w ∈ E, dist z w<δ → |v j z-v j w|<ε) :
    ∃ (V : PParabolic.Space n × ℝ → ℝ) (f : ℕ → ℕ), StrictMono f ∧
      ∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
        TendstoUniformlyOn (fun j => v (f j)) V atTop E := by
  classical
  obtain ⟨K,hKcompact,hKU,hKcofinal⟩ := compact_exhaustion U hU
  have hbounded (m : ℕ) : ∃ C : ℝ, ∀ j z, z ∈ K m → |v j z|≤C :=
    hbound (K m) (hKcompact m) (hKU m)
  have hequi (m : ℕ) : Equicontinuous (fun j (z : K m) => v j z.1) :=
    equicontinuous_on_compact (K m) v (hmod (K m) (hKcompact m) (hKU m))
  obtain ⟨t0,g0,ht0,hg0,hlim0⟩ :=
    compact_stage_select U K v hKcompact hKU hVcont hbounded hequi 0 id
  change TendstoUniformly (fun j z => v (t0 j) z.1) g0 atTop at hlim0
  let base : CompactStage K v 0 :=
    ⟨t0,g0,ht0,hg0,hlim0⟩
  let chain := compact_chain U K v hKcompact hKU hVcont hbounded hequi base
  have hchainStep (m : ℕ) :
      (chain (m+1)).stage.indices = (chain m).stage.indices ∘ (chain (m+1)).selector :=
    compact_chain_step U K v hKcompact hKU hVcont hbounded hequi base m
  let f : ℕ → ℕ := fun j => (chain j).stage.indices j
  have hNestedDist : ∀ m d : ℕ, ∃ t : ℕ → ℕ, StrictMono t ∧
      (chain (m+d)).stage.indices = (chain m).stage.indices ∘ t := by
    intro m d
    induction d with
    | zero =>
        refine ⟨id,strictMono_id,?_⟩
        simp
    | succ d ih =>
        obtain ⟨t,ht,heq⟩ := ih
        refine ⟨t ∘ (chain (m+d+1)).selector,
          ht.comp (chain (m+d+1)).selectorStrict,?_⟩
        calc
          (chain (m+(d+1))).stage.indices = (chain (m+d+1)).stage.indices := by
            congr 1
          _ = (chain (m+d)).stage.indices ∘ (chain (m+d+1)).selector := hchainStep (m+d)
          _ = ((chain m).stage.indices ∘ t) ∘ (chain (m+d+1)).selector :=
            congrArg (fun s : ℕ → ℕ => s ∘ (chain (m+d+1)).selector) heq
          _ = (chain m).stage.indices ∘
              (t ∘ (chain (m+d+1)).selector) := Function.comp_assoc _ _ _
  have hNested (m k : ℕ) (hmk : m ≤ k) :
      ∃ t : ℕ → ℕ, StrictMono t ∧
        (chain k).stage.indices = (chain m).stage.indices ∘ t := by
    obtain ⟨t,ht,heq⟩ := hNestedDist m (k-m)
    refine ⟨t,ht,?_⟩
    have hadd : m+(k-m)=k := by omega
    rw [hadd] at heq
    exact heq
  have hf : StrictMono f := by
    intro a b hab
    obtain ⟨t,ht,heq⟩ := hNested a b (Nat.le_of_lt hab)
    have habt : a < t b := lt_of_lt_of_le hab ((StrictMono.id_le ht) b)
    dsimp [f]
    rw [heq]
    exact (chain a).stage.strict habt
  have hdiagUniform (m : ℕ) :
      TendstoUniformly (fun j (z : K m) => v (f j) z.1) (chain m).stage.limit atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Filter.eventually_atTop.1
      ((Metric.tendstoUniformly_iff.mp (chain m).stage.converges) ε hε)
    apply Filter.eventually_atTop.2
    refine ⟨max m N,?_⟩
    intro j hj z
    have hmj : m≤j := le_trans (le_max_left _ _) hj
    have hNj : N≤j := le_trans (le_max_right _ _) hj
    obtain ⟨t,ht,heq⟩ := hNested m j hmj
    have hNt : N≤t j := le_trans hNj ((StrictMono.id_le ht) j)
    have hindex : f j=(chain m).stage.indices (t j) := by
      dsimp [f]
      rw [heq]
      rfl
    rw [hindex]
    exact hN (t j) hNt z
  have hlimitExists (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
      ∃ a : ℝ, Tendsto (fun j => v (f j) z) atTop (𝓝 a) := by
    obtain ⟨m,hzm⟩ := hKcofinal {z} isCompact_singleton
      (Set.singleton_subset_iff.mpr hz)
    let x : K m := ⟨z,hzm (Set.mem_singleton z)⟩
    exact ⟨(chain m).stage.limit x,(hdiagUniform m).tendsto_at x⟩
  let V : PParabolic.Space n × ℝ → ℝ := fun z =>
    if hz : z ∈ U then Classical.choose (hlimitExists z hz) else 0
  have hVtend (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
      Tendsto (fun j => v (f j) z) atTop (𝓝 (V z)) := by
    dsimp [V]
    rw [dif_pos hz]
    exact Classical.choose_spec (hlimitExists z hz)
  have hVeq (m : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ K m) :
      V z = (chain m).stage.limit ⟨z,hz⟩ := by
    exact tendsto_nhds_unique (hVtend z (hKU m hz))
      ((hdiagUniform m).tendsto_at ⟨z,hz⟩)
  have huniformCompact (m : ℕ) :
      TendstoUniformlyOn (fun j => v (f j)) V atTop (K m) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Filter.eventually_atTop.1
      ((Metric.tendstoUniformly_iff.mp (hdiagUniform m)) (ε/2) (by linarith))
    refine Filter.eventually_atTop.2 ⟨N,?_⟩
    intro j hj z hz
    rw [hVeq m z hz]
    have hdist := hN j hj ⟨z,hz⟩
    exact lt_of_lt_of_le hdist (by linarith)
  have huniformOn (E : Set (PParabolic.Space n × ℝ)) (hE : IsCompact E) (hEU : E ⊆ U) :
      TendstoUniformlyOn (fun j => v (f j)) V atTop E := by
    obtain ⟨m,hEm⟩ := hKcofinal E hE hEU
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Filter.eventually_atTop.1
      ((Metric.tendstoUniformlyOn_iff.mp (huniformCompact m)) ε hε)
    refine Filter.eventually_atTop.2 ⟨N,?_⟩
    intro j hj z hz
    exact hN j hj z (hEm hz)
  exact ⟨V,f,hf,huniformOn⟩

@[expose] public def _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.boundedHomogeneousRegularity (n : ℕ) (p : PParabolic.Exponent) : Prop :=
    (∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      ∀ (u : PParabolic.Space n × ℝ → ℝ), PParabolic.IsWeakSolution p U u →
      ∀ M : ℝ, 0 ≤ M → (∀ᵐ z ∂volume.restrict U, |u z| ≤ M) →
      ∃ v : PParabolic.Space n × ℝ → ℝ,
        v =ᵐ[volume.restrict U] u ∧ PParabolic.IsPParabolic p U v) ∧
    (∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      ∀ (E : Set (PParabolic.Space n × ℝ)), IsCompact E → E ⊆ U →
      ∀ M : ℝ, 0 ≤ M → ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧
        ∀ u : PParabolic.Space n × ℝ → ℝ, PParabolic.IsWeakSolution p U u →
        (∀ᵐ z ∂volume.restrict U, |u z| ≤ M) →
        ∃ v : PParabolic.Space n × ℝ → ℝ,
          v =ᵐ[volume.restrict U] u ∧ PParabolic.IsPParabolic p U v ∧
          ∀ x ∈ E, ∀ y ∈ E, dist x y < δ → |v x-v y| < ε) ∧
    (∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      ∀ u : ℕ → PParabolic.Space n × ℝ → ℝ,
      (∀ j, PParabolic.IsWeakSolution p U (u j)) →
      (∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
        ∃ M : ℝ, 0 ≤ M ∧ ∀ j, ∀ᵐ z ∂volume.restrict E, |u j z| ≤ M) →
      ∃ (v : ℕ → PParabolic.Space n × ℝ → ℝ) (f : PParabolic.Space n × ℝ → ℝ) (φ : ℕ → ℕ),
        (∀ j, v j =ᵐ[volume.restrict U] u j ∧ PParabolic.IsPParabolic p U (v j)) ∧
        StrictMono φ ∧ PParabolic.IsPParabolic p U f ∧
        ∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
          TendstoUniformlyOn (fun j => v (φ j)) f atTop E) ∧
    (∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      ∀ (v : ℕ → PParabolic.Space n × ℝ → ℝ) (f : PParabolic.Space n × ℝ → ℝ),
      (∀ j, PParabolic.IsPParabolic p U (v j)) →
      (∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
        ∃ M : ℝ, ∀ j, ∀ z ∈ E, |v j z| ≤ M) →
      (∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
        TendstoUniformlyOn v f atTop E) → PParabolic.IsPParabolic p U f)

private theorem regularity_of_centered {n : ℕ} (hn : 2≤n)
    (p : PParabolic.Exponent) (centered : PParabolic.Regularity.Internal.LocalEnergy.Weak.centeredHomogeneousOscillationNeighborhoods n p) :
    PParabolic.Regularity.Internal.LocalEnergy.Weak.boundedHomogeneousRegularity n p := by
  refine ⟨?_,?_,?_,?_⟩
  · intro U hU u hu M hM0 hM
    exact bounded_continuous_representative_of_centered p centered U hU u hu M hM0 hM
  · intro U hU E hE hEU M hM0 ε hε
    obtain ⟨δ,hδ,hmod⟩ := common_modulus_of_centered p centered U hU E hE hEU M hM0 ε hε
    refine ⟨δ,hδ,?_⟩
    intro u hu hM
    obtain ⟨v,hvAE,hv⟩ := bounded_continuous_representative_of_centered p centered U hU u hu M hM0 hM
    exact ⟨v,hvAE,hv,hmod u v hu hM hv.1 hvAE⟩
  · intro U hU u hu hb
    have hrep (j : ℕ) : ∃ v : PParabolic.Space n × ℝ → ℝ,
        v =ᵐ[volume.restrict U] u j ∧ PParabolic.IsPParabolic p U v := by
      apply locally_bounded_continuous_representative_of_centered p centered U hU (u j) (hu j)
      intro E hE hEU
      obtain ⟨M,hM0,hM⟩ := hb E hE hEU
      exact ⟨M,hM0,hM j⟩
    choose v hVAe hVpara using hrep
    have hVcont (j : ℕ) : ContinuousOn (v j) U := (hVpara j).1
    have hrawExists (j : ℕ) := PParabolic.IsWeakSolution.Internal.exists_raw_homogeneous p U hU (u j) (hu j)
    choose G hraw using hrawExists
    have hpointBound (E : Set (PParabolic.Space n × ℝ)) (hE : IsCompact E) (hEU : E ⊆ U) :
        ∃ M : ℝ, ∀ j, ∀ z ∈ E, |v j z|≤M := by
      obtain ⟨V,hV,hVc,hVclU,hEV⟩ := exists_compact_open_neighborhood U E hU hE hEU
      obtain ⟨M,hM0,hM⟩ := hb (closure V) hVc hVclU
      refine ⟨M,?_⟩
      intro j z hz
      have hboundV : ∀ᵐ y ∂volume.restrict V, -M≤u j y ∧ u j y≤M := by
        have hm := ae_mono (Measure.restrict_mono subset_closure le_rfl) (hM j)
        filter_upwards [hm] with y hy
        exact abs_le.mp hy
      exact abs_le.mpr (continuous_ae_mem_interval U hU V hV z (hEU hz) (hEV hz)
        (v j) (u j) (hVcont j) (hVAe j) hboundV)
    have hfamilyModulus (E : Set (PParabolic.Space n × ℝ)) (hE : IsCompact E) (hEU : E ⊆ U)
        (ε : ℝ) (hε : 0<ε) :
        ∃ δ : ℝ, 0<δ ∧ ∀ j, ∀ z ∈ E, ∀ w ∈ E,
          dist z w<δ → |v j z-v j w|<ε := by
      obtain ⟨V,hV,hVc,hVclU,hEV⟩ := exists_compact_open_neighborhood U E hU hE hEU
      have hVU : V ⊆ U := subset_closure.trans hVclU
      obtain ⟨M,hM0,hM⟩ := hb (closure V) hVc hVclU
      obtain ⟨δ,hδ,hmod⟩ := common_modulus_of_centered p centered V hV E hE hEV M hM0 ε hε
      refine ⟨δ,hδ,?_⟩
      intro j z hz w hw hdist
      have hweakV : PParabolic.IsWeakSolution p V (u j) :=
        raw_homogeneous_is_weak_solution (raw_homogeneous_restrict (hraw j) hVU)
      have hboundV : ∀ᵐ y ∂volume.restrict V, |u j y|≤M :=
        ae_mono (Measure.restrict_mono subset_closure le_rfl) (hM j)
      have haeV : v j =ᵐ[volume.restrict V] u j :=
        ae_mono (Measure.restrict_mono hVU le_rfl) (hVAe j)
      exact hmod (u j) (v j) hweakV hboundV ((hVcont j).mono hVU) haeV z hz w hw hdist
    obtain ⟨f,φ,hφ,hlim⟩ := locally_uniform_precompact_of_local_modulus U hU v hVcont
      hpointBound hfamilyModulus
    have hsubBound : ∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
        ∃ M : ℝ, ∀ j, ∀ z ∈ E, |v (φ j) z|≤M := by
      intro E hE hEU
      obtain ⟨M,hM⟩ := hpointBound E hE hEU
      exact ⟨M,fun j z hz => hM (φ j) z hz⟩
    have hfpara := (PParabolic.Regularity.Internal.LocalEnergy.Weak.homogeneous_locally_uniform_limit hn p U hU (fun j => v (φ j)) f
      (fun j => hVpara (φ j)) hsubBound hlim).1
    exact ⟨v,f,φ,fun j => ⟨hVAe j,hVpara j⟩,hφ,hfpara,hlim⟩
  · intro U hU v f hv hb hlim
    exact (PParabolic.Regularity.Internal.LocalEnergy.Weak.homogeneous_locally_uniform_limit hn p U hU v f hv hb hlim).1

private theorem raw_homogeneous_to_weak_solution {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ))
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (h : PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn p U u G) : PParabolic.IsWeakSolution p U u := by
  rcases h with ⟨hEnergyOpen, hEquation⟩
  rcases hEnergyOpen with ⟨huMeas, hGMeas, hLocalEnergy⟩
  have hSob : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p U u := by
    refine ⟨huMeas, ?_⟩
    intro D hD b T hbT hC hDU
    have hClosureCylinder : closure (PParabolic.spaceTimeCylinder D b T) = closure D ×ˢ Icc b T := by
      rw [PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo hbT.ne]
    let tm : ℝ := (b + T) / 2
    have htm : tm ∈ Icc b T := by dsimp [tm]; constructor <;> linarith
    have himage : Prod.fst '' (closure D ×ˢ Icc b T) = closure D := by
      ext x
      constructor
      · rintro ⟨⟨y, t⟩, ⟨hy, _⟩, rfl⟩
        exact hy
      · intro hx
        exact ⟨(x, tm), ⟨hx, htm⟩, rfl⟩
    have hDc : IsCompact (closure D) := by
      have hproj := hC.image continuous_fst
      rw [hClosureCylinder, himage] at hproj
      exact hproj
    have hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u G := hLocalEnergy D hD hDc b T hbT (by
      intro z hz
      apply hDU
      rw [hClosureCylinder]
      exact hz)
    obtain ⟨z, hz, hzu⟩ := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.exists_profile (h := hE) hD (hDc.isBounded.subset subset_closure))
    refine ⟨z, hz, ?_⟩
    filter_upwards [hzu] with t ht
    exact ht.1
  refine ⟨hSob, ⟨G, ⟨hGMeas, ?_⟩, ?_⟩⟩
  · intro D hD b T hbT hC hDU
    have hClosureCylinder : closure (PParabolic.spaceTimeCylinder D b T) = closure D ×ˢ Icc b T := by
      rw [PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo hbT.ne]
    have htm : (b + T) / 2 ∈ Icc b T := by constructor <;> linarith
    have himage : Prod.fst '' (closure D ×ˢ Icc b T) = closure D := by
      ext x
      constructor
      · rintro ⟨⟨y, t⟩, ⟨hy, _⟩, rfl⟩
        exact hy
      · intro hx
        exact ⟨(x, (b + T) / 2), ⟨hx, htm⟩, rfl⟩
    have hDc : IsCompact (closure D) := by
      have hproj := hC.image continuous_fst
      rw [hClosureCylinder, himage] at hproj
      exact hproj
    exact hLocalEnergy D hD hDc b T hbT (by
      intro z hz
      apply hDU
      rw [hClosureCylinder]
      exact hz)
  · intro φ
    exact (hEquation φ).2

private theorem singular_representative_as_parabolic {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpLow : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hpHigh : p.val < 2)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ) (hu : PParabolic.IsWeakSolution p U u)
    (M : ℝ) (hM : ∀ᵐ z ∂volume.restrict U, |u z| ≤ M) :
    ∃ V : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn V U ∧ V =ᵐ[volume.restrict U] u ∧ PParabolic.IsPParabolic p U V := by
  obtain ⟨G, hRaw⟩ := PParabolic.IsWeakSolution.Internal.exists_raw_homogeneous p U hU u hu
  obtain ⟨V, hVcont, hVU, hVraw, _, _⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Singular.exists_singular_continuous_homogeneous_representative
      hn p hpLow hpHigh U hU u G hRaw M hM
  exact ⟨V, hVcont, hVU,
    ⟨hVcont, raw_homogeneous_to_weak_solution p U V G hVraw⟩⟩

private theorem singular_bounded_homogeneous_common_modulus {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpLow : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hpHigh : p.val < 2)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (E : Set (PParabolic.Space n × ℝ)) (hE : IsCompact E) (hEU : E ⊆ U)
    (M : ℝ) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ u : PParabolic.Space n × ℝ → ℝ, PParabolic.IsWeakSolution p U u →
        (∀ᵐ z ∂volume.restrict U, |u z| ≤ M) →
        ∃ V : PParabolic.Space n × ℝ → ℝ,
          V =ᵐ[volume.restrict U] u ∧ PParabolic.IsPParabolic p U V ∧
          ∀ x ∈ E, ∀ y ∈ E, dist x y < δ → |V x-V y| < ε := by
  intro ε hε
  obtain ⟨δ, hδ, hAll⟩ := PParabolic.Regularity.Internal.LocalEnergy.Singular.singular_common_local_modulus
    hn p hpLow hpHigh U hU M E hE hEU ε hε
  refine ⟨δ, hδ, ?_⟩
  intro u hu hM
  obtain ⟨G, hRaw⟩ := PParabolic.IsWeakSolution.Internal.exists_raw_homogeneous p U hU u hu
  obtain ⟨V, hVcont, hVU, hVraw, _, hUnique⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Singular.exists_singular_continuous_homogeneous_representative
      hn p hpLow hpHigh U hU u G hRaw M hM
  obtain ⟨W, hWcont, hWAe, hWmod⟩ := hAll u G hRaw hM
  have hWV (x : PParabolic.Space n × ℝ) (hx : x ∈ U) : W x = V x :=
    hUnique W hWcont hWAe x hx
  refine ⟨V, hVU, ⟨hVcont, raw_homogeneous_to_weak_solution p U V G hVraw⟩, ?_⟩
  intro x hx y hy hdist
  calc
    |V x-V y| = |W x-W y| := by rw [hWV x (hEU hx), hWV y (hEU hy)]
    _ < ε := hWmod x hx y hy hdist

private theorem bounded_homogeneous_regularity_singular_front {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hpHigh : p.val < 2) :
    (∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      ∀ (u : PParabolic.Space n × ℝ → ℝ), PParabolic.IsWeakSolution p U u →
      ∀ M : ℝ, 0 ≤ M → (∀ᵐ z ∂volume.restrict U, |u z| ≤ M) →
      ∃ v : PParabolic.Space n × ℝ → ℝ,
        v =ᵐ[volume.restrict U] u ∧ PParabolic.IsPParabolic p U v) ∧
    (∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      ∀ (E : Set (PParabolic.Space n × ℝ)), IsCompact E → E ⊆ U →
      ∀ M : ℝ, 0 ≤ M → ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧
        ∀ u : PParabolic.Space n × ℝ → ℝ, PParabolic.IsWeakSolution p U u →
        (∀ᵐ z ∂volume.restrict U, |u z| ≤ M) →
        ∃ v : PParabolic.Space n × ℝ → ℝ,
          v =ᵐ[volume.restrict U] u ∧ PParabolic.IsPParabolic p U v ∧
          ∀ x ∈ E, ∀ y ∈ E, dist x y < δ → |v x-v y| < ε) := by
  constructor
  · intro U hU u hu M _hM hbound
    obtain ⟨V, _hVcont, hVU, hVpara⟩ :=
      singular_representative_as_parabolic hn p hpLow hpHigh U hU u hu M hbound
    exact ⟨V, hVU, hVpara⟩
  · intro U hU E hE hEU M _hM ε hε
    obtain ⟨δ, hδ, hmod⟩ :=
      singular_bounded_homogeneous_common_modulus hn p hpLow hpHigh U hU E hE hEU M ε hε
    refine ⟨δ, hδ, ?_⟩
    intro u hu hbound
    exact hmod u hu hbound


private theorem centered_from_construction {n : ℕ} (hn : 2≤n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1)<p.val ∧ p.val<2) ∨ 2<p.val)
    (construction : ∀ q : PParabolic.Exponent, 2<q.val → DegenerateConstruction n q) :
    PParabolic.Regularity.Internal.LocalEnergy.Weak.centeredHomogeneousOscillationNeighborhoods n p := by
  rcases hp with hs | hd
  · exact centered_neighborhoods_of_fixed_top_intervals p
      (singular_fixed_top_intervals hn p hs.1 hs.2)
  · exact centered_neighborhoods_of_fixed_top_intervals p
      (exists_degenerate_fixed_top_iteration p hd (construction p hd))

private theorem joint_regularity_from_construction {n : ℕ} (hn : 2≤n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1)<p.val ∧ p.val<2) ∨ 2<p.val)
    (construction : ∀ q : PParabolic.Exponent, 2<q.val → DegenerateConstruction n q) :
    PParabolic.Regularity.Internal.LocalEnergy.Weak.boundedHomogeneousRegularity n p := by
  have hcentered := centered_from_construction hn p hp construction
  have hall := regularity_of_centered hn p hcentered
  rcases hp with hs | _
  · obtain ⟨hrep,hmod⟩ := bounded_homogeneous_regularity_singular_front hn p hs.1 hs.2
    exact ⟨hrep,hmod,hall.2.2.1,hall.2.2.2⟩
  · exact hall

private theorem bounded_homogeneous_regularity_successor {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val) :
    (∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      ∀ (u : PParabolic.Space n × ℝ → ℝ), PParabolic.IsWeakSolution p U u →
      ∀ M : ℝ, 0 ≤ M → (∀ᵐ z ∂volume.restrict U, |u z| ≤ M) →
      ∃ v : PParabolic.Space n × ℝ → ℝ,
        v =ᵐ[volume.restrict U] u ∧ PParabolic.IsPParabolic p U v) ∧
    (∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      ∀ (E : Set (PParabolic.Space n × ℝ)), IsCompact E → E ⊆ U →
      ∀ M : ℝ, 0 ≤ M → ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧
        ∀ u : PParabolic.Space n × ℝ → ℝ, PParabolic.IsWeakSolution p U u →
        (∀ᵐ z ∂volume.restrict U, |u z| ≤ M) →
        ∃ v : PParabolic.Space n × ℝ → ℝ,
          v =ᵐ[volume.restrict U] u ∧ PParabolic.IsPParabolic p U v ∧
          ∀ x ∈ E, ∀ y ∈ E, dist x y < δ → |v x-v y| < ε) ∧
    (∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      ∀ u : ℕ → PParabolic.Space n × ℝ → ℝ,
      (∀ j, PParabolic.IsWeakSolution p U (u j)) →
      (∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
        ∃ M : ℝ, 0 ≤ M ∧ ∀ j, ∀ᵐ z ∂volume.restrict E, |u j z| ≤ M) →
      ∃ (v : ℕ → PParabolic.Space n × ℝ → ℝ) (f : PParabolic.Space n × ℝ → ℝ) (φ : ℕ → ℕ),
        (∀ j, v j =ᵐ[volume.restrict U] u j ∧ PParabolic.IsPParabolic p U (v j)) ∧
        StrictMono φ ∧ PParabolic.IsPParabolic p U f ∧
        ∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
          TendstoUniformlyOn (fun j => v (φ j)) f atTop E) ∧
    (∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      ∀ (v : ℕ → PParabolic.Space n × ℝ → ℝ) (f : PParabolic.Space n × ℝ → ℝ),
      (∀ j, PParabolic.IsPParabolic p U (v j)) →
      (∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
        ∃ M : ℝ, ∀ j, ∀ z ∈ E, |v j z| ≤ M) →
      (∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
        TendstoUniformlyOn v f atTop E) → PParabolic.IsPParabolic p U f) := by
  exact joint_regularity_from_construction hn p hp
    (fun q hq => PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_degenerate_good_bottom_oscillation_construction hn q hq)

/-- Fixed-top intervals in the degenerate range `p > 2`. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.fixedTopIntervals_of_degenerate {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) : PParabolic.Regularity.Internal.LocalEnergy.Weak.fixedTopIntervals n p :=
  Wiener.LocalEnergy.Weak.exists_degenerate_fixed_top_iteration p hp
    (PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_degenerate_good_bottom_oscillation_construction hn p hp)

/-- Fixed-top intervals in the singular range `2n/(n+1) < p < 2`. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.fixedTopIntervals_of_singular {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpLow : 2*(n:ℝ)/((n:ℝ)+1) < p.val)
    (hpHigh : p.val < 2) : PParabolic.Regularity.Internal.LocalEnergy.Weak.fixedTopIntervals n p :=
  Wiener.LocalEnergy.Weak.singular_fixed_top_intervals hn p hpLow hpHigh

private theorem regularity_of_centered_general {n : ℕ} (hn : 1 ≤ n)
    (hlimit : ∀ {n : ℕ}, 1 ≤ n → ∀ (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (_hU : IsOpen U)
    (v : ℕ → PParabolic.Space n × ℝ → ℝ) (u : PParabolic.Space n × ℝ → ℝ)
    (_hv : ∀ j, PParabolic.IsPParabolic p U (v j))
    (_hb : ∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
      ∃ M : ℝ, ∀ j, ∀ z ∈ E, |v j z| ≤ M)
    (_hlim : ∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
      TendstoUniformlyOn v u atTop E),
    PParabolic.IsPParabolic p U u ∧
    ∃ (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      (∀ j, PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn p U (v j) (G j)) ∧ PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn p U u H ∧
      ∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
        Tendsto (fun j => eLpNorm (fun z => PParabolic.Equation.pFlux p (G j z)-PParabolic.Equation.pFlux p (H z)) 1
          (volume.restrict E)) atTop (𝓝 0))
    (p : PParabolic.Exponent) (centered : PParabolic.Regularity.Internal.LocalEnergy.Weak.centeredHomogeneousOscillationNeighborhoods n p) :
    PParabolic.Regularity.Internal.LocalEnergy.Weak.boundedHomogeneousRegularity n p := by
  refine ⟨?_,?_,?_,?_⟩
  · intro U hU u hu M hM0 hM
    exact bounded_continuous_representative_of_centered p centered U hU u hu M hM0 hM
  · intro U hU E hE hEU M hM0 ε hε
    obtain ⟨δ,hδ,hmod⟩ := common_modulus_of_centered p centered U hU E hE hEU M hM0 ε hε
    refine ⟨δ,hδ,?_⟩
    intro u hu hM
    obtain ⟨v,hvAE,hv⟩ := bounded_continuous_representative_of_centered p centered U hU u hu M hM0 hM
    exact ⟨v,hvAE,hv,hmod u v hu hM hv.1 hvAE⟩
  · intro U hU u hu hb
    have hrep (j : ℕ) : ∃ v : PParabolic.Space n × ℝ → ℝ,
        v =ᵐ[volume.restrict U] u j ∧ PParabolic.IsPParabolic p U v := by
      apply locally_bounded_continuous_representative_of_centered p centered U hU (u j) (hu j)
      intro E hE hEU
      obtain ⟨M,hM0,hM⟩ := hb E hE hEU
      exact ⟨M,hM0,hM j⟩
    choose v hVAe hVpara using hrep
    have hVcont (j : ℕ) : ContinuousOn (v j) U := (hVpara j).1
    have hrawExists (j : ℕ) := PParabolic.IsWeakSolution.Internal.exists_raw_homogeneous p U hU (u j) (hu j)
    choose G hraw using hrawExists
    have hpointBound (E : Set (PParabolic.Space n × ℝ)) (hE : IsCompact E) (hEU : E ⊆ U) :
        ∃ M : ℝ, ∀ j, ∀ z ∈ E, |v j z|≤M := by
      obtain ⟨V,hV,hVc,hVclU,hEV⟩ := exists_compact_open_neighborhood U E hU hE hEU
      obtain ⟨M,hM0,hM⟩ := hb (closure V) hVc hVclU
      refine ⟨M,?_⟩
      intro j z hz
      have hboundV : ∀ᵐ y ∂volume.restrict V, -M≤u j y ∧ u j y≤M := by
        have hm := ae_mono (Measure.restrict_mono subset_closure le_rfl) (hM j)
        filter_upwards [hm] with y hy
        exact abs_le.mp hy
      exact abs_le.mpr (continuous_ae_mem_interval U hU V hV z (hEU hz) (hEV hz)
        (v j) (u j) (hVcont j) (hVAe j) hboundV)
    have hfamilyModulus (E : Set (PParabolic.Space n × ℝ)) (hE : IsCompact E) (hEU : E ⊆ U)
        (ε : ℝ) (hε : 0<ε) :
        ∃ δ : ℝ, 0<δ ∧ ∀ j, ∀ z ∈ E, ∀ w ∈ E,
          dist z w<δ → |v j z-v j w|<ε := by
      obtain ⟨V,hV,hVc,hVclU,hEV⟩ := exists_compact_open_neighborhood U E hU hE hEU
      have hVU : V ⊆ U := subset_closure.trans hVclU
      obtain ⟨M,hM0,hM⟩ := hb (closure V) hVc hVclU
      obtain ⟨δ,hδ,hmod⟩ := common_modulus_of_centered p centered V hV E hE hEV M hM0 ε hε
      refine ⟨δ,hδ,?_⟩
      intro j z hz w hw hdist
      have hweakV : PParabolic.IsWeakSolution p V (u j) :=
        raw_homogeneous_is_weak_solution (raw_homogeneous_restrict (hraw j) hVU)
      have hboundV : ∀ᵐ y ∂volume.restrict V, |u j y|≤M :=
        ae_mono (Measure.restrict_mono subset_closure le_rfl) (hM j)
      have haeV : v j =ᵐ[volume.restrict V] u j :=
        ae_mono (Measure.restrict_mono hVU le_rfl) (hVAe j)
      exact hmod (u j) (v j) hweakV hboundV ((hVcont j).mono hVU) haeV z hz w hw hdist
    obtain ⟨f,φ,hφ,hlim⟩ := locally_uniform_precompact_of_local_modulus U hU v hVcont
      hpointBound hfamilyModulus
    have hsubBound : ∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
        ∃ M : ℝ, ∀ j, ∀ z ∈ E, |v (φ j) z|≤M := by
      intro E hE hEU
      obtain ⟨M,hM⟩ := hpointBound E hE hEU
      exact ⟨M,fun j z hz => hM (φ j) z hz⟩
    have hfpara := (hlimit hn p U hU (fun j => v (φ j)) f
      (fun j => hVpara (φ j)) hsubBound hlim).1
    exact ⟨v,f,φ,fun j => ⟨hVAe j,hVpara j⟩,hφ,hfpara,hlim⟩
  · intro U hU v f hv hb hlim
    exact (hlimit hn p U hU v f hv hb hlim).1

/-- Full-range bounded homogeneous regularity, assuming the generalized limit
theorem `hlimit` and fixed-top intervals `hfix`. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.boundedHomogeneousRegularity_of_fixedTopIntervals {n : ℕ} (hn : 1 ≤ n)
    (hlimit : ∀ {n : ℕ}, 1 ≤ n → ∀ (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (_hU : IsOpen U)
    (v : ℕ → PParabolic.Space n × ℝ → ℝ) (u : PParabolic.Space n × ℝ → ℝ)
    (_hv : ∀ j, PParabolic.IsPParabolic p U (v j))
    (_hb : ∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
      ∃ M : ℝ, ∀ j, ∀ z ∈ E, |v j z| ≤ M)
    (_hlim : ∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
      TendstoUniformlyOn v u atTop E),
    PParabolic.IsPParabolic p U u ∧
    ∃ (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      (∀ j, PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn p U (v j) (G j)) ∧ PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn p U u H ∧
      ∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
        Tendsto (fun j => eLpNorm (fun z => PParabolic.Equation.pFlux p (G j z)-PParabolic.Equation.pFlux p (H z)) 1
          (volume.restrict E)) atTop (𝓝 0))
    (p : PParabolic.Exponent) (hfix : PParabolic.Regularity.Internal.LocalEnergy.Weak.fixedTopIntervals n p) : PParabolic.Regularity.Internal.LocalEnergy.Weak.boundedHomogeneousRegularity n p :=
  Wiener.LocalEnergy.Weak.regularity_of_centered_general hn hlimit p (Wiener.LocalEnergy.Weak.centered_neighborhoods_of_fixed_top_intervals p hfix)

end Wiener.LocalEnergy.Weak

namespace PParabolic.Regularity

/-- On an open set, a function has a continuous representative if each point has open neighborhoods on which
its almost-everywhere values lie in intervals whose widths tend to zero. -/
theorem exists_continuous_representative_of_ae_interval_bounds {n : ℕ}
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (C : U → ℕ → Set (PParabolic.Space n × ℝ))
    (hCopen : ∀ y j, IsOpen (C y j))
    (hCcenter : ∀ y j, (y : PParabolic.Space n × ℝ) ∈ C y j)
    (Ω : U → ℕ → ℝ) (hΩ : ∀ y, Tendsto (Ω y) atTop (𝓝 0))
    (u : PParabolic.Space n × ℝ → ℝ)
    (hstage : ∀ y j, ∃ a b : ℝ, b-a=Ω y j ∧
      ∀ᵐ z ∂volume.restrict (C y j), a ≤ u z ∧ u z ≤ b) :
    ∃ W : PParabolic.Space n × ℝ → ℝ, ContinuousOn W U ∧ W =ᵐ[volume.restrict U] u := by
  exact Wiener.LocalEnergy.Weak.continuous_representative_of_pointwise_ae_intervals
    U hU C hCopen hCcenter Ω hΩ u hstage

end PParabolic.Regularity
