/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.Boundary.Coefficient.Selection.IntrinsicWitness
public import PParabolic.Coefficient.Vocabulary
public import PParabolic.Coefficient.Wiener.Statements
public import PParabolic.Coefficient.Wiener.Condensers.ReceivingUnionData
public import PParabolic.Coefficient.Wiener.SourceObjects
public import PParabolic.Regularity.Coefficient.Continuity.Iteration
public import PParabolic.Regularity.Continuity.RepresentativeOverlap
public import PParabolic.Coefficient.Capacity.CompactPotential
public import PParabolic.Coefficient.Capacity.ParabolicCapacity
public import PParabolic.Coefficient.Wiener.Terms.PotentialWienerTerm
public import PParabolic.Coefficient.Wiener.Terms.IntrinsicWienerTerm
public import PParabolic.Coefficient.Wiener.Terms
import PParabolic.Boundary.Coefficient.Selection.Adapters
import PParabolic.Regularity.Continuity.LowSetTimeSegments
import PParabolic.Regularity.Continuity.RawTruncationEnergy
import PParabolic.Regularity.Continuity.LogarithmicClock
import PParabolic.Regularity.Continuity.ZeroSetPoincareOnCube
import PParabolic.Coefficient.Capacity.Reference
import PParabolic.Coefficient.Foundations.Representatives
import PParabolic.Coefficient.Wiener.Series
import PParabolic.Coefficient.Regularity.SingularPositivity
import PParabolic.Coefficient.Comparison.StoppedCylinders
import PParabolic.Coefficient.Capacity.CompactPotentialCharacterization
import PParabolic.Coefficient.Capacity.ParabolicCapacityCharacterization

/-! Test condenser geometry and interior Hölder estimates for the coefficient Wiener criterion. -/

@[expose] public section

section SingularPositivity

open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff InnerProductSpace

namespace PParabolic.Coefficient.Continuity.Internal

open Equation.LocalEnergy.Scaling (affineSpace)

theorem _root_.PParabolic.Coefficient.Internal.affine_timeOnly_zero (n : ℕ) :
    affineSpace (0 : Space n) 1 = id :=
  _root_.PParabolic.Coefficient.Internal.dr8_affine_timeOnly_zero n

theorem _root_.PParabolic.Coefficient.Internal.wiener_exists_log_window_receiver
    (n : ℕ) (hn : 2 ≤ n) (p : Exponent) {ν Λ : ℝ}
    (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧
      ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
        (w : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
        IsWeakSupersolutionWith p A (cube 16 0 ×ˢ Ioi (0 : ℝ)) w G →
        (∀ᵐ z ∂volume.restrict (cube 16 0 ×ˢ Ioi (0 : ℝ)), 0 ≤ w z) →
        ∀ (a L k : ℝ), 0 < a → 0 < k → k^(2-p.val) ≤ L →
          volume.real {z ∈ cube (n := n) 8 0 ×ˢ Ioo a (a+L) | w z < k} ≤
            β * L * volume.real (cube (n := n) 8 0) →
          ∃ l b : ℝ, a ≤ l ∧ l < b ∧ b ≤ a+L ∧
            ∀ᵐ z ∂volume.restrict (cube (n := n) 4 0 ×ˢ Ioo l b), k/2 ≤ w z :=
  _root_.PParabolic.Coefficient.Internal.exists_log_window_receiver n hn p hν hΛ

theorem _root_.PParabolic.Coefficient.Internal.wiener_exists_log_segment_physical_slice
    {n : ℕ} (hn : 1 ≤ n) {p : Exponent}
    {A : StructureOperator n} {U : Set (Space n × ℝ)}
    {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hu : IsWeakSupersolutionWith p A U u G)
    (y : Space n) {s T r M k a b : ℝ}
    (hT : 0 < T) (hr : 0 < r) (hM : 0 < M) (ha : 0 < a) (hab : a < b)
    (hroom : closure (cube (4*r) y) ×ˢ Icc s (s+T) ⊆ U)
    (hfloor : ∀ᵐ z ∂volume.restrict (cube (n := n) 4 0 ×ˢ Ioo a b),
      k ≤ M⁻¹*Real.exp (z.2/(2-p.val)) *
        u (y+r • z.1,s+T*(1-Real.exp (-z.2)))) :
    ∃ τ ∈ Ioo a b, let t := s+T*(1-Real.exp (-τ))
      t ∈ Ioo s (s+T) ∧
      (∀ᵐ x ∂volume.restrict (cube (4*r) y), M*Real.exp (-τ/(2-p.val))*k ≤ u (x,t)) ∧
      Integrable (fun x => u (x,t)) (volume.restrict (cube (4*r) y)) ∧
      Tendsto (fun h : ℝ => (ENNReal.ofReal h)⁻¹ * ∫⁻ v in Ioo 0 h,
        eLpNorm (fun x => u (x,t+v)-u (x,t)) 1 (volume.restrict (cube (4*r) y)))
        (𝓝[>] 0) (𝓝 0) :=
  _root_.PParabolic.Coefficient.Internal.exists_log_segment_physical_slice hn hu y hT hr hM ha hab hroom hfloor

theorem _root_.PParabolic.Coefficient.Internal.wiener_logarithmic_donor_density
    {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (hp : p.val < 2)
    (u : Space n × ℝ → ℝ) {T L ell β τ₀ S : ℝ} (hT : 0 < T)
    (hell : 0 < ell) (hellL : ell ≤ L) (hβ : 0 < β) (hτ₀ : 0 < τ₀)
    (hDonor : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ENNReal.ofReal β * volume (cube (n := n) 4 0) ≤
        volume {x ∈ cube (n := n) 4 0 | L < u (x,t)}) :
    let k₀ := ell * Real.exp (τ₀/(2-p.val))
    let w (z : Space n × ℝ) := Real.exp (z.2/(2-p.val))*u (z.1,T*(1-Real.exp (-z.2)))
    ∀ᵐ τ ∂volume.restrict (Ioo τ₀ (τ₀+S)),
      (β * volume.real (cube (n := n) 4 0) / volume.real (cube (n := n) 8 0)) *
          volume.real (cube (n := n) 8 0) ≤
        volume.real {x ∈ cube (n := n) 8 0 | k₀ < w (x,τ)} :=
  _root_.PParabolic.Coefficient.Internal.logarithmic_donor_density hn p hp u hT hell hellL hβ hτ₀ hDonor

theorem _root_.PParabolic.Coefficient.Internal.wiener_forward_from_selected_slice
    {n : ℕ} {p : Exponent} {A : StructureOperator n}
    {U : Set (Space n × ℝ)} {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    {d t M δ a η : ℝ} (ht : 0 ≤ t) (_hM : 0 < M) (hta : t ≤ a) (hη : η ≤ M/2)
    (hend : t + (M^(2-p.val)*(4:ℝ)^p.val)*d = δ)
    (hroom : closure (cube (n := n) 4 0) ×ˢ Icc 0 δ ⊆ U)
    (hnon : ∀ᵐ z ∂volume.restrict (cube (n := n) 16 0 ×ˢ Ioo 0 δ), 0 ≤ u z)
    (hfloor : ∀ᵐ x ∂volume.restrict (cube (n := n) 4 0), M ≤ u (x,t))
    (htrace : Tendsto (fun h : ℝ => (ENNReal.ofReal h)⁻¹ * ∫⁻ v in Ioo 0 h,
      eLpNorm (fun x => u (x,t+v)-u (x,t)) 1 (volume.restrict (cube (n := n) 4 0))) (𝓝[>] 0) (𝓝 0))
    (hforward : let T := M^(2-p.val)*(4:ℝ)^p.val
      IsWeakSupersolutionWith p A U u G →
      closure (cube (n := n) 4 0) ×ˢ Icc t (t+T*d) ⊆ U →
      (∀ᵐ z ∂volume.restrict (cube (n := n) 4 0 ×ˢ Ioo t (t+T*d)), 0 ≤ u z) →
      (∀ᵐ x ∂volume.restrict (cube (n := n) 4 0), M ≤ u (x,t)) →
      Tendsto (fun h : ℝ => (ENNReal.ofReal h)⁻¹ * ∫⁻ v in Ioo 0 h,
        eLpNorm (fun x => u (x,t+v)-u (x,t)) 1 (volume.restrict (cube (n := n) 4 0))) (𝓝[>] 0) (𝓝 0) →
      ∀ᵐ z ∂volume.restrict (cube (n := n) (4/2) 0 ×ˢ Ioo t (t+T*d)), M/2 ≤ u z)
    (hu : IsWeakSupersolutionWith p A U u G) :
    ∀ᵐ z ∂volume.restrict (cube (n := n) 2 0 ×ˢ Ioo a δ), η ≤ u z :=
  _root_.PParabolic.Coefficient.Internal.forward_from_selected_slice ht _hM hta hη hend hroom hnon hfloor htrace hforward hu

theorem _root_.PParabolic.Coefficient.Internal.exists_singular_unit_positivity
    (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    (hp : p.val < 2) {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ η δ ε : ℝ, η ∈ Ioo 0 1 ∧ δ ∈ Ioo 0 1 ∧ ε ∈ Ioo 0 1 ∧
      UnitPositivityEstimate n p ν Λ (1/2) η δ (1-ε) :=
  _root_.PParabolic.Coefficient.Internal.dr8_exists_singular_unit_positivity n hn p hp hν hΛ

theorem _root_.PParabolic.Coefficient.Internal.UnitPositivityEstimate.to_positivityEstimate
    {n : ℕ} {p : Exponent}
    {ν Λ α η c lag : ℝ} (hUnit : UnitPositivityEstimate n p ν Λ α η c lag) :
    PositivityEstimate n p ν Λ α η c lag :=
  _root_.PParabolic.Coefficient.Internal.dr8_unit_positivity_to_positivityEstimate hUnit

end PParabolic.Coefficient.Continuity.Internal

namespace PParabolic.Coefficient.Harnack

open Continuity (cube)
open Propagation (deficitGradient)
open Equation.LocalEnergy.Weak (HasEnergyOn)

theorem _root_.PParabolic.Coefficient.Internal.wiener_exists_forward_lower_of_average_trace
    (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
      (U : Set (Space n × ℝ)) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
      (y : Space n) (s r M d : ℝ), 0 < r → 0 < M → 0 < d → d ≤ τ →
      let T := M^(2-p.val)*r^p.val
      IsWeakSupersolutionWith p A U u G →
      closure (cube r y) ×ˢ Icc s (s+T*d) ⊆ U →
      (∀ᵐ z ∂volume.restrict (cube r y ×ˢ Ioo s (s+T*d)), 0 ≤ u z) →
      (∀ᵐ x ∂volume.restrict (cube r y), M ≤ u (x,s)) →
      Tendsto (fun h : ℝ => (ENNReal.ofReal h)⁻¹ * ∫⁻ a in Ioo 0 h,
        eLpNorm (fun x => u (x,s+a)-u (x,s)) 1 (volume.restrict (cube r y)))
        (𝓝[>] 0) (𝓝 0) →
      ∀ᵐ z ∂volume.restrict (cube (r/2) y ×ˢ Ioo s (s+T*d)), M/2 ≤ u z :=
  _root_.PParabolic.Coefficient.Internal.exists_forward_lower_of_average_trace n hn p hν hΛ

theorem _root_.PParabolic.Coefficient.Internal.wiener_exists_donor_persistence_of_right_l1_trace_all_exponents
    (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ)
    (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ c L β : ℝ, 0 < c ∧ c < 1 ∧ 0 < L ∧ 0 < β ∧ β ≤ 1/2 ∧
      ∀ (k s : ℝ), 0 < k →
      let T := s+c*k^(2-p.val)
      let D := Metric.ball (0 : Space n) 1
      let K := Metric.ball (0 : Space n) 4
      ∀ (U : Set (Space n × ℝ)) (A : StructureOperator n) [IsPStructure p ν Λ A]
        (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) (f₀ : Space n → ℝ),
        closure D ×ˢ Icc s T ⊆ U →
        IsWeakSupersolutionWith p A U u G →
        (∀ᵐ z ∂volume.restrict (spaceTimeCylinder D s T), 0 ≤ u z) →
        Integrable f₀ (volume.restrict D) →
        (∀ ε > 0, ∃ d > 0, ∀ h : ℝ, 0 < h → h < d →
          (∫ t in Ioo s (s+h), ∫ x in D, |u (x,t)-f₀ x|) < ε*h) →
        ENNReal.ofReal γ * volume D ≤ (volume.restrict D) {x | k ≤ f₀ x} →
        ∀ᵐ t ∂volume.restrict (Ioo s T),
          ENNReal.ofReal β * volume K ≤ volume {x | x ∈ K ∧ L*k < u (x,t)} :=
  _root_.PParabolic.Coefficient.Internal.exists_donor_persistence_of_right_l1_trace_all_exponents n hn p hν hΛ γ hγ hγ1

theorem _root_.PParabolic.Coefficient.Internal.wiener_exists_log_window_exhaustion
    (s : ℝ) {S : ℝ} (hS : 0 < S) :
    ∃ b : ℕ → ℝ, Monotone b ∧ (∀ j, s+S/2 < b j ∧ b j < s+S) ∧
      (⋃ j, Ioo (s+S/2) (b j)) = Ioo (s+S/2) (s+S) :=
  _root_.PParabolic.Coefficient.Internal.exists_log_window_exhaustion s hS

theorem _root_.PParabolic.Coefficient.Internal.wiener_strict_slice_band_bound_radius_eight
    {n : ℕ} (hn : 2 ≤ n) {p : Exponent} {a b k β L : ℝ}
    (hk : 0 < k) (hkL : k ≤ L) (hβ : 0 < β) (hβ1 : β ≤ 1)
    {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hE : HasEnergyOn p (Metric.ball 0 8) a b u G)
    (hfrac : ∀ᵐ t ∂volume.restrict (Ioo a b),
      β*(volume (Metric.ball (0 : Space n) 8)).toReal ≤
        (volume {x | x ∈ Metric.ball (0 : Space n) 8 ∧ L < u (x,t)}).toReal) :
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      (k/2)*(volume.restrict (Metric.ball (0 : Space n) 8)).real {x | u (x,t) ≤ k/2} ≤
        (16*(1+β⁻¹)*(n:ℝ)) * ∫ x in {x | k/2 < u (x,t) ∧ u (x,t) < k}, ‖G (x,t)‖
          ∂volume.restrict (Metric.ball (0 : Space n) 8) :=
  _root_.PParabolic.Coefficient.Internal.strict_slice_band_bound_radius_eight hn hk hkL hβ hβ1 hE hfrac

theorem _root_.PParabolic.Coefficient.Internal.wiener_exists_forward_band_energy_on_log_window
    (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ C > 0, ∀ (s S k : ℝ), 0 < S → 0 < k → k^2 ≤ k^p.val*S →
      ∀ (U : Set (Space n × ℝ)) (A : StructureOperator n) [IsPStructure p ν Λ A]
        (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
        let Q := spaceTimeCylinder (Metric.ball (0 : Space n) 16) s (s+S)
        let W := spaceTimeCylinder (Metric.ball (0 : Space n) 8) (s+S/2) (s+S)
        Q ⊆ U → IsWeakSupersolutionWith p A U u G →
        (∀ᵐ z ∂volume.restrict Q, 0 ≤ u z) →
        let g := fun z => ‖deficitGradient k u G z‖^p.val
        Integrable g (volume.restrict W) ∧ ∫ z in W, g z ≤ C*k^p.val*S :=
  _root_.PParabolic.Coefficient.Internal.exists_forward_band_energy_on_log_window n hn p hν hΛ

theorem _root_.PParabolic.Coefficient.Internal.wiener_exists_log_window_low_set
    (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    (hp : p.val < 2) {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ)
    (β : ℝ) (hβ : 0 < β) (hβ1 : β ≤ 1) :
    ∃ C > 0, ∀ (m : ℕ), 1 ≤ m → ∀ (L₀ s S : ℝ), 0 < L₀ → 2*L₀^(2-p.val) ≤ S →
      let D := Metric.ball (0 : Space n) 8
      let Q := spaceTimeCylinder (Metric.ball (0 : Space n) 16) s (s+S)
      let W := spaceTimeCylinder D (s+S/2) (s+S)
      ∀ (U : Set (Space n × ℝ)) (A : StructureOperator n) [IsPStructure p ν Λ A]
        (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
        Q ⊆ U → IsWeakSupersolutionWith p A U u G →
        (∀ᵐ z ∂volume.restrict Q, 0 ≤ u z) →
        (∀ᵐ t ∂volume.restrict (Ioo s (s+S)), β*(volume D).toReal ≤
          (volume {x | x ∈ D ∧ L₀ < u (x,t)}).toReal) →
        volume (W ∩ {z | u z < L₀/(2:ℝ)^m}) ≤ ENNReal.ofReal
          (C*S*(m:ℝ)^(-((p.val-1)/p.val))) :=
  _root_.PParabolic.Coefficient.Internal.exists_log_window_low_set n hn p hp hν hΛ β hβ hβ1

end PParabolic.Coefficient.Harnack

namespace PParabolic.Coefficient.Continuity.Internal

/-- Euclidean geometry for the outer cube. -/
private theorem cube_subset_ball_at {n : ℕ} (hn : 1 ≤ n) (R c : ℝ)
    (hR : 0 < R) (hc : c = 1/(2*Real.sqrt (n : ℝ))) (y : Space n) :
    cube (16*(c*R)) y ⊆ ballAt y (8*R) := by
  intro x hx
  change (∀ i, |x i-y i| < 16*(c*R)) at hx
  have hcR : 0 < 16*(c*R) := by rw [hc]; positivity
  have hsum : (∑ i : Fin n, ((x-y) i)^2) < (n : ℝ)*(16*(c*R))^2 := by
    have hcoord (i : Fin n) : ((x-y) i)^2 < (16*(c*R))^2 := by
      have h := hx i
      rw [← Pi.sub_apply] at h
      nlinarith [sq_abs ((x-y) i), mul_pos (sub_pos.mpr h) (by positivity :
        0 < 16*(c*R)+|(x-y) i|)]
    simpa using (Finset.sum_lt_sum (fun i _ => (hcoord i).le)
      ⟨⟨0, by omega⟩, Finset.mem_univ _, hcoord _⟩ :
        (∑ i : Fin n, ((x-y) i)^2) < ∑ _i : Fin n, (16*(c*R))^2)
  have hscale : (n : ℝ)*(16*(c*R))^2 = (8*R)^2 := by
    have hsqrt : Real.sqrt (n : ℝ)^2 = n := Real.sq_sqrt (by positivity)
    rw [hc]
    field_simp
    nlinarith only [hsqrt]
  change spatialLength (x-y) < 8*R
  nlinarith [Analysis.spatialLength_sq (x-y), hsum, hscale,
    show 0 ≤ spatialLength (x-y) by unfold spatialLength; positivity]

/-- For a positive scale R with σ < c/4, the receiving ball of radius 8σR is contained in the
coordinate cube of radius 2cR. -/
private theorem ball_at_subset_cube {n : ℕ} (R c σ : ℝ) (hR : 0 < R)
    (hσ : σ < c/4) (y : Space n) :
    ballAt y (8*(σ*R)) ⊆ cube (2*(c*R)) y := by
  intro x hx i
  have hsum : ((x-y) i)^2 ≤ (spatialLength (x-y))^2 := by
    rw [Analysis.spatialLength_sq]
    exact Finset.single_le_sum (fun j _ => sq_nonneg ((x-y) j)) (Finset.mem_univ i)
  have hcoord : |(x-y) i| ≤ spatialLength (x-y) := by
    have hlen : 0 ≤ spatialLength (x-y) := by unfold spatialLength; positivity
    nlinarith only [hsum, sq_abs ((x-y) i), abs_nonneg ((x-y) i), hlen]
  have hstep : 8*(σ*R) < 2*(c*R) := by
    nlinarith only [mul_lt_mul_of_pos_right (show 8*σ < 2*c by linarith only [hσ]) hR]
  exact hcoord.trans_lt ((show spatialLength (x-y) < 8*(σ*R) from hx).trans hstep)

/-- Choose the contraction scale and the exact time exponent for `cor:capacity-wiener`. -/
private theorem exists_small_iteration_scale {n : ℕ} (hn : 1 ≤ n) {p θ β : ℝ}
    (hp : 1 < p) (hβ : β ∈ Ioo 0 1) (hθ : θ ∈ Ioo 0 1) :
    ∃ σ χ : ℝ, 0 < σ ∧ σ < (1/(2*Real.sqrt (n:ℝ)))/4 ∧ 8*σ < 1 ∧
      θ^(2-p)*σ^p < min β (1/2:ℝ) ∧
      χ = p + (2-p)*Real.log θ/Real.log σ ∧ 1 < χ := by
  let c : ℝ := 1/(2*Real.sqrt (n:ℝ))
  let a := θ^(2-p)
  let m := min β (1/2:ℝ)
  let v := (2-p)*Real.log θ
  let l := |v|/(p-1)+1
  have hc : 0 < c := by dsimp only [c]; positivity
  have ha : 0 < a := Real.rpow_pos_of_pos hθ.1 _
  have hm : 0 < m := lt_min hβ.1 (by norm_num)
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hp₁ : 0 < p-1 := sub_pos.mpr hp
  let b := (m/a)^(1/p)
  have hb : 0 < b := Real.rpow_pos_of_pos (div_pos hm ha) _
  let d := min (min (c/4) (1/8:ℝ)) (min b (Real.exp (-l)))
  have hd : 0 < d := lt_min (lt_min (by positivity) (by norm_num))
    (lt_min hb (Real.exp_pos _))
  let σ := d/2
  have hσ : 0 < σ := by dsimp only [σ]; positivity
  have hσd : σ < d := by dsimp only [σ]; linarith
  have hσc : σ < c/4 := hσd.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hσ₈ : σ < 1/8 := hσd.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hσb : σ < b := hσd.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hσe : σ < Real.exp (-l) :=
    hσd.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hpow : b^p = m/a := by
    dsimp only [b]
    rw [← Real.rpow_mul (div_nonneg hm.le ha.le), one_div, inv_mul_cancel₀ hp₀.ne', Real.rpow_one]
  have hρ : a*σ^p < m := by
    rw [← lt_div_iff₀' ha, ← hpow]
    exact Real.rpow_lt_rpow hσ.le hσb hp₀
  have hLog : Real.log σ < -l := by
    rw [← Real.log_exp (-l)]
    exact Real.log_lt_log hσ hσe
  have hs₀ : 0 < -Real.log σ := neg_pos.mpr (Real.log_neg hσ (by linarith))
  have hv : v / (-Real.log σ) < p-1 := by
    have hq : |v| / (p-1) < -Real.log σ := by dsimp only [l] at hLog; linarith
    rw [div_lt_iff₀ hp₁] at hq
    rw [mul_comm] at hq
    exact (div_lt_iff₀ hs₀).mpr ((le_abs_self v).trans_lt hq)
  have hχ : 1 < p + v/Real.log σ := by
    rw [div_neg] at hv
    linarith only [hv]
  exact ⟨σ, _, hσ, hσc, by linarith, hρ, rfl, hχ⟩

/-- Measurability of the Euclidean receiver. -/
private theorem isOpen_centered_ball {n : ℕ} (y : Space n) (r : ℝ) : IsOpen (ballAt y r) := by
  apply isOpen_lt _ continuous_const
  simpa only [Analysis.spatialLength_eq_norm, Function.comp_apply,
    HilbertVec.ofVecL_apply, Pi.sub_apply, id_eq] using
    ((HilbertVec.ofVecL n).continuous.comp (continuous_id.sub continuous_const)).norm

/-- In dimension at least one, iterate the structural contraction estimate on nested cylinders with
intrinsic clocks and simultaneous upper and lower bounds. -/
private theorem exists_iteration_estimate_of_contraction {n : ℕ} (hn : 1 ≤ n)
    {p : Exponent} {ν Λ KD β θ : ℝ} (hKD : 0 < KD) (hβ : β ∈ Ioo 0 1)
    (hθ : θ ∈ Ioo 0 1) (hStep : ContractionEstimate n p ν Λ KD β θ) :
    ∃ K σ χ : ℝ, 0 < K ∧ K = KD*(1/(2*Real.sqrt (n : ℝ)))^p.val ∧
      0 < σ ∧ σ < (1/(2*Real.sqrt (n : ℝ)))/4 ∧ 8*σ < 1 ∧
      θ^(2-p.val)*σ^p.val < min β (1/2 : ℝ) ∧
      χ = p.val + (2-p.val)*Real.log θ/Real.log σ ∧ 1 < χ ∧
      IterationEstimate n p ν Λ K β θ σ χ := by
  classical
  obtain ⟨σ, χ, hσ, hσc, hσ8, hρ, hχ, hχ1⟩ :=
    exists_small_iteration_scale hn p.one_lt hβ hθ
  let c : ℝ := 1/(2*Real.sqrt (n:ℝ))
  let K : ℝ := KD*c^p.val
  have hc : 0 < c := by dsimp [c]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have hσ1 : σ < 1 := by linarith
  have hρβ := hρ.trans_le (min_le_left β (1/2))
  have hRatioNonneg : 0 ≤ θ^(2-p.val)*σ^p.val :=
    mul_nonneg (Real.rpow_nonneg hθ.1.le _) (Real.rpow_nonneg hσ.le _)
  have hRatioLeOne : θ^(2-p.val)*σ^p.val ≤ 1 :=
    (hρ.trans_le (min_le_right β (1/2))).le.trans (by norm_num)
  refine ⟨K, σ, χ, hK, rfl, hσ, hσc, hσ8, hρ, hχ, hχ1, ?_⟩
  intro R₀ ω₀ fixedTop x₀ hR₀ hω₀ c R width H S C T
  have hRpos (j : ℕ) : 0 < R j := mul_pos (pow_pos hσ j) hR₀
  have hωpos (j : ℕ) : 0 < width j := mul_pos (pow_pos hθ.1 j) hω₀
  have hHpos (j : ℕ) : 0 < H j :=
    mul_pos (mul_pos hK (Real.rpow_pos_of_pos (hωpos j) _)) (Real.rpow_pos_of_pos (hRpos j) _)
  have hRsucc (j : ℕ) : R (j+1) = σ * R j := by dsimp [R]; rw [pow_succ]; ring
  have hωsucc (j : ℕ) : width (j+1) = θ * width j := by dsimp [width]; rw [pow_succ]; ring
  have hHsucc (j : ℕ) : H (j+1) = H j * (θ^(2-p.val)*σ^p.val) := by
    dsimp only [H]
    rw [hRsucc, hωsucc, Real.mul_rpow hθ.1.le (hωpos j).le,
      Real.mul_rpow hσ.le (hRpos j).le]
    ring
  have hσχ : σ^χ = θ^(2-p.val)*σ^p.val := by
    rw [hχ, Real.rpow_def_of_pos hσ, Real.rpow_def_of_pos hθ.1, Real.rpow_def_of_pos hσ,
      ← Real.exp_add]
    apply congrArg Real.exp
    field_simp [ne_of_lt (Real.log_neg hσ hσ1)]
    ring
  have hClock (j : ℕ) : H j = H 0 * (θ^(2-p.val)*σ^p.val)^j := by
    induction j with
    | zero => simp
    | succ j ih => rw [hHsucc, ih, pow_succ]; ring
  have hOuter (j : ℕ) : cube (16*(c*R j)) x₀ ⊆ ballAt x₀ (8*R j) :=
    cube_subset_ball_at hn (R j) c (hRpos j) rfl x₀
  have hInside (j : ℕ) : ballAt x₀ (8*R (j+1)) ⊆ cube (2*(c*R j)) x₀ := by
    rw [hRsucc]
    exact ball_at_subset_cube (R j) c σ (hRpos j) hσc x₀
  have hTimeFit (j : ℕ) : H (j+1) < β*H j := by
    rw [hHsucc, mul_comm β]
    exact mul_lt_mul_of_pos_left hρβ (hHpos j)
  have hNext (j : ℕ) : S (j+1) ⊆ T j :=
    Set.prod_mono (hInside j) (Ioo_subset_Ioo (by linarith [hTimeFit j]) le_rfl)
  refine ⟨fun j => ⟨hClock j, ?_⟩,
    fun j => Set.prod_mono (closure_mono (hOuter j)) Subset.rfl,
    fun j => ⟨hTimeFit j, Set.prod_mono (hInside j)
      (Icc_subset_Icc (by linarith [hTimeFit j]) le_rfl)⟩, ?_⟩
  · rw [mul_comm (j : ℝ) χ, Real.rpow_mul hσ.le, Real.rpow_natCast, hσχ]
    exact hClock j
  intro A hA U u G hu hStart m hBound
  have hCover (j : ℕ) : closure (ballAt x₀ (8*R j)) ×ˢ Icc (fixedTop-H j) fixedTop ⊆ U := by
    have hRle : R j ≤ R₀ := mul_le_of_le_one_left hR₀.le (pow_le_one₀ hσ.le hσ1.le)
    have hHle : H j ≤ H 0 := by
      rw [hClock j]
      exact mul_le_of_le_one_right (hHpos 0).le
        (pow_le_one₀ hRatioNonneg hRatioLeOne)
    refine (Set.prod_mono (closure_mono ?_) (Icc_subset_Icc (by linarith) le_rfl)).trans hStart
    intro x hx
    exact (show spatialLength (x-x₀) < 8*R j from hx).trans_le
      (mul_le_mul_of_nonneg_left hRle (by norm_num))
  have hCsub (j : ℕ) : C j ⊆ S j := Set.prod_mono (hOuter j) Subset.rfl
  let State (j : ℕ) := {l : ℝ // ∀ᵐ z ∂volume.restrict (S j), l ≤ u z ∧ u z ≤ l+width j}
  let initial : State 0 := ⟨m, by simpa [width] using hBound⟩
  have step (j : ℕ) (st : State j) :
      ∃ l : ℝ, ∀ᵐ z ∂volume.restrict (T j), l ≤ u z ∧ u z ≤ l+θ*width j := by
    have hScale : KD*(width j)^(2-p.val)*(c*R j)^p.val = H j := by
      dsimp [H,K]
      rw [Real.mul_rpow hc.le (hRpos j).le]
      ring
    have hApply := hStep A hA U u G hu x₀ fixedTop st.val (c*R j) (width j)
      (mul_pos hc (hRpos j)) (hωpos j)
    dsimp only at hApply
    rw [hScale] at hApply
    exact hApply ((Set.prod_mono (closure_mono (hOuter j)) Subset.rfl).trans (hCover j))
      (st.property.filter_mono (ae_mono (Measure.restrict_mono (hCsub j) le_rfl)))
  let next (j : ℕ) (st : State j) : State (j+1) :=
    ⟨Classical.choose (step j st), by
      rw [hωsucc]
      exact (Classical.choose_spec (step j st)).filter_mono
        (ae_mono (Measure.restrict_mono (hNext j) le_rfl))⟩
  let states : (j : ℕ) → State j := Nat.rec initial next
  let low : ℕ → ℝ := fun j => (states j).val
  have hSource (j : ℕ) :
      ∀ᵐ z ∂volume, z ∈ S j → low j ≤ u z ∧ u z ≤ low j+width j :=
    (ae_restrict_iff' ((isOpen_centered_ball _ _).prod isOpen_Ioo).measurableSet).mp (states j).property
  have hReceiver (j : ℕ) :
      ∀ᵐ z ∂volume, z ∈ T j → low (j+1) ≤ u z ∧ u z ≤ low (j+1)+θ*width j := by
    have hMeas : MeasurableSet (T j) := by
      dsimp only [T, cube]
      rw [PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube_eq_ball hn
        (by positivity : 0 < 2*(c*R j)) x₀]
      exact (Metric.isOpen_ball.prod isOpen_Ioo).measurableSet
    exact (ae_restrict_iff' hMeas).mp (Classical.choose_spec (step j (states j)))
  have hGood := (ae_all_iff.mpr hSource).and (ae_all_iff.mpr hReceiver)
  refine ⟨low, rfl, _, ae_iff.mp hGood, ?_⟩
  intro z hz j
  have h := not_not.mp hz
  exact ⟨h.1 j, fun hz => h.1 j (hCsub j hz), h.2 j, fun hz => h.2 j (hNext j hz)⟩


end PParabolic.Coefficient.Continuity.Internal

end SingularPositivity

open Set Filter MeasureTheory
open scoped Topology

namespace PParabolic.Coefficient.Internal

open PParabolic.Boundary.Internal.Necessity (potentialTestData)
open PParabolic.Coefficient.Continuity (ballAt)

/-- The degenerate trial condensers fit on a common tail for every admissible increment. -/
theorem _root_.PParabolic.Coefficient.Internal.degenerate_cylinder_fit
    {n : ℕ} (p : Exponent) (hdeg : 2 < p.val) (w : IntrinsicConstants)
    (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ) (a : ℝ) (ha : 0 < a) :
    Tendsto (fun j : ℕ => 8 * w.L * a ^ ((p.val - 2) / p.val) *
      (intrinsicTime j) ^ (1 / (2 * p.val))) atTop (𝓝 0) ∧
      ∃ J : ℕ, ∀ (j : {j : ℕ // 0 < j}), J ≤ j.val →
        ∀ (q : ℝ) (hq : 0 < q) (hqa : q ≤ a),
          let d := intrinsicCapacityData p Θ hΘ w.L w.four_lt_L a ha j q hq hqa
          8 * w.L * (intrinsicRadius p j.val q hq) / (potentialScale p j.val) ≤
            8 * w.L * a ^ ((p.val - 2) / p.val) * (intrinsicTime j.val) ^ (1 / (2 * p.val)) ∧
          d.compactSet ⊆ (potentialTestData p Θ hΘ a ha j.val).compactSet ∧
          euclideanBall (n := n) d.radius ⊆ euclideanBall (2 * (potentialScale p j.val)) := by
  have hL : 1 < 8 * w.L := by linarith [w.four_lt_L]
  have hp : 0 < p.val := p.pos
  have hpow : 0 < 1 / (2 * p.val) := by positivity
  have htime : Tendsto intrinsicTime atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hscale : Tendsto (potentialScale p) atTop (𝓝 0) := by
    change Tendsto (fun j : ℕ => intrinsicTime j ^ (1 / (2 * p.val))) atTop (𝓝 0)
    have hc := (Real.continuous_rpow_const hpow.le).continuousAt (x := (0 : ℝ))
    simpa only [Function.comp_def, Real.zero_rpow hpow.ne'] using hc.tendsto.comp htime
  have hlimit : Tendsto (fun j : ℕ => 8 * w.L * a ^ ((p.val - 2) / p.val) *
      potentialScale p j) atTop (𝓝 0) := by
    simpa only [mul_zero] using hscale.const_mul (8 * w.L * a ^ ((p.val - 2) / p.val))
  refine ⟨hlimit, ?_⟩
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (hlimit.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨J, ?_⟩
  intro j hj q hq hqa d
  obtain ⟨hr, hd, _, _, _, hcompact, _, _⟩ :=
    intrinsicCondenserFormula p Θ hΘ w.L w.four_lt_L a ha j q hq hqa
  obtain ⟨htest, htestData⟩ := potentialTestSets p Θ hΘ j
  obtain ⟨hs, hrpos, _⟩ := Equation.Internal.Sufficiency.intrinsic_radius_identity p j.val q hq
  have hR := Boundary.Necessity.potentialScale_pos p j.val
  have hratio : 8 * w.L * intrinsicRadius p j.val q hq / potentialScale p j.val =
      8 * w.L * q ^ ((p.val - 2) / p.val) * potentialScale p j.val := by
    have hqexp : (p.val - 2) * (1 / p.val) = (p.val - 2) / p.val := by ring
    have hsexp : 1 / p.val - 1 / (2 * p.val) = 1 / (2 * p.val) := by
      field_simp
      ring
    rw [hr, Real.mul_rpow (Real.rpow_nonneg hq.le _) hs.le, ← Real.rpow_mul hq.le, hqexp,
      ← mul_assoc, mul_div_assoc, potentialScale, ← Real.rpow_sub hs, hsexp]
  have hbound : 8 * w.L * intrinsicRadius p j.val q hq / potentialScale p j.val ≤
      8 * w.L * a ^ ((p.val - 2) / p.val) * potentialScale p j.val := by
    rw [hratio]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hq.le hqa (div_nonneg (sub_nonneg.mpr hdeg.le) hp.le))
        (zero_le_one.trans hL.le)) hR.le
  have htrial : 8 * w.L * intrinsicRadius p j.val q hq < potentialScale p j.val := by
    simpa only [one_mul] using (div_lt_iff₀ hR).mp (hbound.trans_lt (hJ j.val hj))
  have hspatial : intrinsicRadius p j.val q hq < potentialScale p j.val :=
    (lt_mul_of_one_lt_left hrpos hL).trans htrial
  refine ⟨hbound, ?_, ?_⟩
  · rw [hcompact, (htestData a ha).1, htest]
    exact inter_subset_inter_right _ (Set.prod_mono
      (closure_mono (fun x hx => (show spatialLength x < _ from hx).trans hspatial)) Subset.rfl)
  · rw [hd]
    intro x hx
    exact (show spatialLength x < _ from hx).trans
      (htrial.trans (by linarith only [hR]))

/-- The slice and union are compact in the original cylinder at the original height. -/
theorem _root_.PParabolic.Coefficient.Internal.receiving_geometry
    {n : ℕ} (p : Exponent) (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ)
    (a : ℝ) (ha : 0 < a) (j : {j : ℕ // 0 < j}) :
    let d := potentialTestData p Θ hΘ a ha j.val
    let e := receivingSliceData p Θ hΘ a ha j
    let f := receivingUnionData p Θ hΘ a ha j
    e.compactSet = closure (euclideanBall (n := n) (receivingRadius p j)) ×ˢ ({0} : Set ℝ) ∧
    f.compactSet = d.compactSet ∪ e.compactSet ∧
    IsCompact e.compactSet ∧ IsCompact f.compactSet ∧
    e.compactSet ⊆ Capacity.cylinder d ∧ f.compactSet ⊆ Capacity.cylinder d ∧
    d.compactSet ⊆ Prod.snd ⁻¹' Iic (-2 * (intrinsicTime j.val)) ∧
    e.radius = d.radius ∧ f.radius = d.radius ∧ e.bottom = d.bottom ∧ f.bottom = d.bottom ∧
    e.top = d.top ∧ f.top = d.top ∧ e.height = a ∧ f.height = a := by
  intro d e f
  have hpast : d.compactSet ⊆ Prod.snd ⁻¹' Iic (-2 * intrinsicTime j.val) := by
    obtain ⟨htest, htestData⟩ := potentialTestSets p Θ hΘ j
    rw [(htestData a ha).1, htest]
    exact fun _ hz => hz.2.2.2
  exact ⟨rfl, rfl, e.isCompact, f.isCompact, e.subset, f.subset, hpast,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option linter.unusedVariables false in
/-- Compare a successful intrinsic trial with the prescribed potential. -/
theorem _root_.PParabolic.Coefficient.Internal.prescribed_lower
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (w : IntrinsicConstants) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (hrec : ReceptionAt p A w)
    (Θ : PerronDomain n) (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier)
    (a : ℝ) (ha : 0 < a) (j : {j : ℕ // 0 < j}) (q : ℝ) (hq : 0 < q) (hqa : q ≤ a)
    (htrial : w.Cstar * q * (intrinsicRadius p j.val q hq) ^ n <
      parabolicCapacity hn p hp ν Λ ν₁ A (CapacityDatum.ofBall
        (intrinsicCapacityData p Θ.carrier Θ.isOpen w.L w.four_lt_L a ha j q hq hqa)))
    (hK : (intrinsicCapacityData p Θ.carrier Θ.isOpen w.L w.four_lt_L a ha j q hq hqa).compactSet ⊆
      (potentialTestData p Θ.carrier Θ.isOpen a ha j.val).compactSet)
    (hB : euclideanBall (n := n)
        (intrinsicCapacityData p Θ.carrier Θ.isOpen w.L w.four_lt_L a ha j q hq hqa).radius ⊆
      euclideanBall (potentialTestData p Θ.carrier Θ.isOpen a ha j.val).radius) :
    ∃ hz : (0 : Space n × ℝ) ∈ continuation
        (CapacityDatum.ofBall
          (intrinsicCapacityData p Θ.carrier Θ.isOpen w.L w.four_lt_L a ha j q hq hqa)).domain
        (CapacityDatum.ofBall
          (intrinsicCapacityData p Θ.carrier Θ.isOpen w.L w.four_lt_L a ha j q hq hqa)).bottom,
      let v := compactPotential hn p hp ν Λ ν₁ A (CapacityDatum.ofBall
        (intrinsicCapacityData p Θ.carrier Θ.isOpen w.L w.four_lt_L a ha j q hq hqa)) ⟨0, hz⟩;
      v ≤ a * (potentialWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen a ha j) ∧
        (2 < p.val → q ≤ v) ∧ (p.val < 2 → w.c₀ * q ≤ v) := by
  let r := intrinsicRadius p j.val q hq
  let s := intrinsicTime j.val
  let d := Coefficient.CapacityDatum.ofBall
    (intrinsicCapacityData p Θ.carrier Θ.isOpen w.L w.four_lt_L a ha j q hq hqa)
  let e := Coefficient.CapacityDatum.ofBall (potentialTestData p Θ.carrier Θ.isOpen a ha j.val)
  have hde : continuation d.domain d.bottom ⊆ continuation e.domain e.bottom :=
    Set.prod_mono hB Subset.rfl
  obtain ⟨hs, hr, _⟩ :=
    Equation.Internal.Sufficiency.intrinsic_radius_identity p j.val q hq
  have hL : 0 < w.L := by linarith [w.four_lt_L]
  have hz : (0 : Space n × ℝ) ∈ continuation d.domain d.bottom := by
    change spatialLength (0 : Space n) < 8 * w.L * r ∧ -5 * s < 0
    exact ⟨by simpa [spatialLength, HilbertVec.ofVec] using (show 0 < 8 * w.L * r by positivity), by linarith⟩
  let zd : continuation d.domain d.bottom := ⟨0, hz⟩
  let ze : continuation e.domain e.bottom := ⟨0, hde hz⟩
  have hdVal := ((compactPotential_characterization hn p hp ν Λ ν₁ A d _).mpr rfl zd).1
  have heVal := ((compactPotential_characterization hn p hp ν Λ ν₁ A e _).mpr rfl ze).1
  have hc := (parabolicCapacity_characterization hn p hp ν Λ ν₁ A d _).mpr rfl
  have ht : q ∈ intrinsicTrialSet p A w Θ.carrier Θ.isOpen a ha j.val :=
    ⟨j.property, hq, hqa, _, hc.1, htrial⟩
  have hreceive : ReceivesOn p A w q r s d :=
    received_intrinsic_trial p A w hrec Θ.carrier Θ.isOpen a ha j.val q hq ht
  refine ⟨hz, ?_, ?_, ?_⟩
  · have hobs : ∀ z ∈ continuation e.domain e.bottom,
        d.compactSet.indicator (fun _ => d.height) z ≤
          e.compactSet.indicator (fun _ => e.height) z := by
      intro z _
      by_cases hzK : z ∈ d.compactSet
      · have heK : z ∈ e.compactSet := hK hzK
        rw [indicator_of_mem hzK, indicator_of_mem heK]
        exact le_rfl
      · rw [indicator_of_notMem hzK]
        exact indicator_nonneg (fun _ _ => ha.le) _
    have hdom := Internal.compactBalayageMonoReference hn p hp ν Λ ν₁ A d _
      (isOpen_continuation e.domain e.bottom) hde zd
    have hmono := Analysis.Comparison.lowerRegularization_mono_on
      (continuation e.domain e.bottom) _ _
      (fun z _ => Internal.pointwiseReduction_mono (p := p) (A := A) hobs z) (0 : Space n × ℝ)
    have horder : continuationReduction p A d zd ≤ continuationReduction p A e ze :=
      hdom.trans hmono
    have hreal := EReal.coe_le_coe_iff.mp (hdVal.trans_le (horder.trans_eq heVal.symm))
    rw [Coefficient.potentialWienerTerm, mul_div_cancel₀ _ ha.ne']
    exact hreal
  · intro hp₂
    have hx : (0 : Space n) ∈ euclideanBall (w.L * r) := by
      change spatialLength (0 : Space n) < w.L * r
      simpa [spatialLength, HilbertVec.ofVec] using mul_pos hL hr
    obtain ⟨h0, hh⟩ := hreceive.1 hp₂ 0 hx 0 ⟨by linarith, by linarith⟩
    exact EReal.coe_le_coe_iff.mp (hh.trans_eq hdVal.symm)
  · intro hp₂
    have hx : (0 : Space n) ∈ euclideanBall r := by
      change spatialLength (0 : Space n) < r
      simpa [spatialLength, HilbertVec.ofVec] using hr
    have hηs : 0 ≤ w.η * s := mul_nonneg w.η_pos.le hs.le
    obtain ⟨h0, hh⟩ := hreceive.2 hp₂ 0 hx 0 ⟨by linarith, hηs⟩
    exact EReal.coe_le_coe_iff.mp (hh.trans_eq hdVal.symm)

set_option linter.unusedVariables false in
/-- The fitting threshold at a positive paper index. -/
theorem _root_.PParabolic.Coefficient.Internal.singular_fitting_cutoff
    {n : ℕ} (p : Exponent) (hp : p.val < 2) (w : IntrinsicConstants)
    (A : StructureOperator n) (hrec : ReceptionAt p A w) (j : {j : ℕ // 0 < j}) :
    intrinsicFittingCutoff p w j.val =
      (8 * w.L) ^ (p.val / (2 - p.val)) * (2 : ℝ) ^ (-(j.val : ℝ) / (2 * (2 - p.val))) := by
  exact intrinsicFittingCutoff_eq p hp w j.val

set_option linter.unusedVariables false in
/-- The earlier potential is parabolic on the neighborhood of the receiving slice. -/
theorem _root_.PParabolic.Coefficient.Internal.source_free_slice_neighborhood
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Θ : PerronDomain n) (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier)
    (a : ℝ) (ha : 0 < a) (j : {j : ℕ // 0 < j}) :
    let d := CapacityDatum.ofBall (potentialTestData p Θ.carrier Θ.isOpen a ha j.val);
    ∃ old : Space n × ℝ → ℝ,
      (∀ z : continuation d.domain d.bottom, old z.val = compactPotential hn p hp ν Λ ν₁ A
        (CapacityDatum.ofBall (potentialTestData p Θ.carrier Θ.isOpen a ha j.val)) z) ∧
      closure (euclideanBall (n := n) (receivingRadius p j)) ×ˢ ({0} : Set ℝ) ⊆
        (euclideanBall (n := n) (2 * (potentialScale p j.val)) ×ˢ
          Ioo (-(intrinsicTime j.val)) (intrinsicTime j.val)) ∧
      PParabolic.Coefficient.IsParabolic p A
        (euclideanBall (n := n) (2 * (potentialScale p j.val)) ×ˢ
          Ioo (-(intrinsicTime j.val)) (intrinsicTime j.val)) old ∧
      (∀ z ∈ (euclideanBall (n := n) (2 * (potentialScale p j.val)) ×ˢ
        Ioo (-(intrinsicTime j.val)) (intrinsicTime j.val)), old z ∈ Icc 0 a) := by
  intro d
  let s := intrinsicTime j.val
  let R := potentialScale p j.val
  let U := euclideanBall (n := n) (2 * R) ×ˢ Ioo (-s) s
  have hs : 0 < s := by dsimp [s, intrinsicTime]; positivity
  obtain ⟨hSlice, _, _, _, hSliceIn, _, hPast, _, _, _, _, _, _, _, _⟩ :=
    receiving_geometry p Θ.carrier Θ.isOpen a ha j
  have hSU : closure (euclideanBall (n := n) (receivingRadius p j)) ×ˢ
      ({0} : Set ℝ) ⊆ U := by
    intro z hz
    have hh := hSliceIn (hSlice ▸ hz)
    change z.1 ∈ euclideanBall (2 * R) ∧ _ at hh
    have hz0 : z.2 = 0 := hz.2
    exact ⟨hh.1, by rw [hz0]; exact ⟨neg_lt_zero.mpr hs, hs⟩⟩
  have hUV : U ⊆ continuation d.domain d.bottom \ d.compactSet := by
    intro z hz
    refine ⟨⟨hz.1, ?_⟩, ?_⟩
    · change -5 * s < z.2
      have ht := hz.2.1
      linarith
    · intro hzK
      have ht : z.2 ≤ -2 * s := hPast hzK
      have ht' := hz.2.1
      linarith
  obtain ⟨old, _, hOld, _, _, hWeak, hCont⟩ :=
    Internal.compactBalayageOffSupport hn p hp ν Λ ν₁ A d
  have hReal := (compactPotential_characterization hn p hp ν Λ ν₁ A d _).mp hOld
  refine ⟨old, fun z => congrFun hReal z, hSU, ⟨hCont.mono hUV, ?_⟩, ?_⟩
  · exact hWeak.restrict ((Analysis.isOpen_euclideanBall _).prod isOpen_Ioo) hUV
  · exact fun z hz => (hOld ⟨z, (hUV hz).1⟩).2

section SliceTrace

open scoped ENNReal
open Classical

open Analysis.Comparison (comparisonBox comparisonBoundary spatialBox lowerRegularization)
open Analysis.Internal.Comparison
  (lowerRegularization_is_lsc_envelope lowerRegularization_eq_of_open_subset)
open Equation.Internal.Comparison (comparisonBox_closure spatialBox_isOpen)
open Supersolutions.Internal.Comparison (comparisonBoundary_subset_closure_box)

/-- Before the cut, a majorant for the earlier obstacle can be capped and
continued by the constant height. Lower regularization supplies its value at the cut. -/
private theorem before_slice_reduction {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ)
    (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    {U : Set (Space n × ℝ)} (hU : IsOpen U) {ψ χ : Space n × ℝ → ℝ}
    {a τ : ℝ} (ha : 0 ≤ a) (hcap : ∀ y ∈ U, χ y ≤ a)
    (hbefore : ∀ y ∈ U, y.2 < τ → χ y = ψ y)
    (hat : ∀ y ∈ U, y.2 = τ → χ y = 0)
    {z : Space n × ℝ} (hzU : z ∈ U) (hzτ : z.2 < τ) :
    lowerRegularization U (Internal.pointwiseReduction p A U χ) z ≤
      lowerRegularization U (Internal.pointwiseReduction p A U ψ) z := by
  let V := U ∩ Prod.snd ⁻¹' Iio τ
  have hV : IsOpen V := hU.inter (isOpen_Iio.preimage continuous_snd)
  have hc := (Internal.realConstants hn p hp ν Λ ν₁ A U hU a).2.1
  have hraw (y : Space n × ℝ) (hy : y ∈ V) :
      Internal.pointwiseReduction p A U χ y ≤ Internal.pointwiseReduction p A U ψ y := by
    apply le_iInf
    intro w
    let W (z : Space n × ℝ) : EReal :=
      if z.2 < τ then min (a : EReal) (w.val z) else a
    let F := lowerRegularization U W
    obtain ⟨hlsc, hminor, hgreat⟩ := lowerRegularization_is_lsc_envelope U hU W
    have hWle (z : Space n × ℝ) : W z ≤ (a : EReal) := by
      by_cases hz : z.2 < τ <;> simp [W, hz]
    have hmin (z : Space n × ℝ) (hz : z ∈ U) : min (a : EReal) (w.val z) ≤ F z :=
      hgreat (fun v => min (a : EReal) (w.val v)) (hc.2.1.inf w.property.1.1)
        (fun v _ => by by_cases hv : v.2 < τ <;> simp [W, hv]) z hz
    have hnonneg (z : Space n × ℝ) (hz : z ∈ U) : 0 ≤ F z :=
      (le_min (EReal.coe_nonneg.mpr ha) (w.property.2 z hz).1).trans (hmin z hz)
    have hF : Internal.IsSuperparabolic p A U F := by
      refine ⟨hlsc, fun z hz => (EReal.bot_lt_zero.trans_le (hnonneg z hz)).ne', ?_, ?_⟩
      · exact fun z hz => subset_closure ⟨hz, ((hminor z hz).trans_lt
          ((hWle z).trans_lt (EReal.coe_lt_top a))).ne⟩
      · intro lo hi b c hlo hbc hfit v hv hpar hbd
        let Q := comparisonBox lo hi b c
        have hQ : IsOpen Q := (spatialBox_isOpen lo hi).prod isOpen_Ioo
        have hQU : Q ⊆ U := subset_closure.trans hfit
        have hBd (z) (hz : z ∈ comparisonBoundary lo hi b c) : (v z : EReal) ≤ W z :=
          (hbd z hz).trans (hminor z (hfit (comparisonBoundary_subset_closure_box lo hi b c hbc hz)))
        have hcapV : ∀ z ∈ Q, (v z : EReal) ≤ (a : EReal) :=
          hc.2.2.2.2 lo hi b c hlo hbc hfit v hv hpar
            (fun z hz => (hBd z hz).trans (hWle z))
        apply Analysis.Comparison.le_lowerRegularization_of_continuousOn U Q hQ hQU W v
          (hv.mono subset_closure)
        intro z hz
        by_cases ht : z.2 < τ
        · rw [show W z = min (a : EReal) (w.val z) from if_pos ht]
          refine le_min (hcapV z hz) ?_
          obtain ⟨c', hzc', hc'⟩ := exists_between (lt_min hz.2.2 ht)
          have hbc' := hz.2.1.trans hzc'
          have htime := (lt_min_iff.mp hc')
          have hsub : comparisonBox lo hi b c' ⊆ Q :=
            fun x hx => ⟨hx.1, hx.2.1, hx.2.2.trans htime.1⟩
          have hcl := closure_mono hsub
          have hBd' (x) (hx : x ∈ comparisonBoundary lo hi b c') :
              x ∈ comparisonBoundary lo hi b c ∧ x.2 < τ := by
            rcases hx with hx | hx
            · have hxb : x.2 = b := hx.2
              exact ⟨Or.inl hx, hxb ▸ hbc'.trans htime.2⟩
            · exact ⟨Or.inr ⟨hx.1, hx.2.1, hx.2.2.trans htime.1.le⟩,
                hx.2.2.trans_lt htime.2⟩
          exact w.property.1.2.2.2 lo hi b c' hlo hbc' (hcl.trans hfit) v
            (hv.mono hcl) ⟨hpar.1.mono hsub,
              hpar.2.restrict ((spatialBox_isOpen lo hi).prod isOpen_Ioo) hsub⟩
            (fun x hx => by
              have hh := hBd' x hx
              exact (hBd x hh.1).trans
                (by simpa only [W, if_pos hh.2] using min_le_right (a : EReal) (w.val x)))
            z ⟨hz.1, hz.2.1, hzc'⟩
        · simpa only [W, if_neg ht] using hcapV z hz
    have hmajor : F ∈ Internal.pointwiseMajorants p A U χ := by
      refine ⟨hF, fun z hz => ⟨hnonneg z hz, ?_⟩⟩
      rcases lt_trichotomy z.2 τ with ht | ht | ht
      · exact (le_min (EReal.coe_le_coe_iff.mpr (hcap z hz))
          (by rw [hbefore z hz ht]; exact (w.property.2 z hz).2)).trans (hmin z hz)
      · rw [hat z hz ht, EReal.coe_zero]
        exact hnonneg z hz
      · let O := U ∩ Prod.snd ⁻¹' Ioi τ
        have hO : IsOpen O := hU.inter (isOpen_Ioi.preimage continuous_snd)
        have hFa : (a : EReal) ≤ F z :=
          Analysis.Comparison.le_lowerRegularization_of_continuousOn U O hO inter_subset_left W
            (fun _ => a) continuousOn_const (fun x hx => by
              have hx' : τ < x.2 := hx.2
              rw [show W x = (a : EReal) from if_neg (not_lt_of_gt hx')]) z ⟨hz, ht⟩
        exact (EReal.coe_le_coe_iff.mpr (hcap z hz)).trans hFa
    have hy' : y.2 < τ := hy.2
    exact (iInf_le (fun m : Internal.pointwiseMajorants p A U χ => m.val y) ⟨F, hmajor⟩).trans
      ((hminor y hy.1).trans (by simpa only [W, if_pos hy'] using min_le_right (a : EReal) (w.val y)))
  have hzV : z ∈ V := ⟨hzU, hzτ⟩
  rw [lowerRegularization_eq_of_open_subset hV inter_subset_left _ hzV,
    lowerRegularization_eq_of_open_subset hV inter_subset_left _ hzV]
  exact Analysis.Comparison.lowerRegularization_mono_on V _ _ (fun y hy => hraw y hy) z

/-- Inside the receiving ball, a homogeneous comparison solution starts at height
`a` at the chosen point and has zero lateral data on a smaller box. -/
private theorem slice_lower_comparator {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ)
    (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    {D F : Set (Space n)} {b s a : ℝ} (hb : b < 0) (hs : 0 < s) (ha : 0 ≤ a)
    (hF : IsOpen F) (hFD : F ⊆ D) {x : Space n} (hx : x ∈ F) :
    ∃ (l : Space n × ℝ → ℝ),
      Tendsto (fun t : ℝ => l (x,t)) (𝓝[>] 0) (𝓝 a) ∧
      ∀ (ψ : Space n × ℝ → ℝ),
        (∀ y ∈ F, a ≤ ψ (y,0)) →
        ∀ t ∈ Ioo (0 : ℝ) s, (l (x,t) : EReal) ≤ lowerRegularization (D ×ˢ Ioi b)
          (Internal.pointwiseReduction p A (D ×ˢ Ioi b) ψ) (x,t) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hF x hx
  let ρ := r / 2
  have hρ : 0 < ρ := half_pos hr
  let lo : Space n := fun i => x i - ρ
  let hi : Space n := fun i => x i + ρ
  let E := spatialBox lo hi
  let C := closure E ×ˢ Icc (0 : ℝ) s
  let Q := comparisonBox lo hi 0 s
  have hlo (i : Fin n) : lo i < hi i := by dsimp [lo, hi]; linarith
  have hE : E = Metric.ball x ρ := by
    ext y
    change (∀ i, x i - ρ < y i ∧ y i < x i + ρ) ↔ dist y x < ρ
    rw [dist_pi_lt_iff hρ]
    exact forall_congr' fun i => by rw [Real.dist_eq, abs_lt]; constructor <;> intro H <;>
      constructor <;> linarith [H.1, H.2]
  have hEF : closure E ⊆ F := by
    rw [hE]
    exact Metric.closure_ball_subset_closedBall.trans
      ((Metric.closedBall_subset_ball (by dsimp [ρ]; linarith)).trans hball)
  have hC : closure Q = C := comparisonBox_closure lo hi hs
  have hfit : closure Q ⊆ D ×ˢ Ioi b := by
    rw [hC]
    exact prod_mono (hEF.trans hFD) (fun _ ht => hb.trans_le ht.1)
  have hfaces (i : Fin n) : Function.Injective (fun js : Fin 1 × Bool =>
      if js.2 then hi i else lo i) := by
    rintro ⟨j, c⟩ ⟨k, d⟩ heq
    refine Prod.ext (Subsingleton.elim _ _) ?_
    cases c <;> cases d <;> simp_all [ne_of_lt (hlo i), ne_of_gt (hlo i)]
  have hEL : Analysis.HasLipschitzBoundary E := by
    simpa only [E, iUnion_const] using
      (Dirichlet.Internal.Comparison.distinct_box_union_lipschitz_boundary hn
        (fun _ : Fin 1 => lo) (fun _ => hi) (fun _ => hlo) hfaces)
  let B := parabolicBoundary E 0 s
  let g (z : Space n × ℝ) := a * max (1 - dist z.1 x / ρ) 0
  have hg : Continuous g := by dsimp [g]; fun_prop
  obtain ⟨l, hlC, hlQ, hlB, _⟩ :=
    (stopped_dirichlet_limit hn p hp ν Λ ν₁ A E (spatialBox_isOpen lo hi)
      ((Equation.Internal.Comparison.spatialBox_closure_isCompact lo hi).isBounded.subset
        subset_closure)
      hEL 0 s hs).1 (⟨fun z : B => g z, hg.comp continuous_subtype_val⟩ : C(B, ℝ))
  have hlCl : ContinuousOn l (closure Q) := by rw [hC]; exact hlC
  have hxE : x ∈ E := by rw [hE]; exact Metric.mem_ball_self hρ
  have hxC : (x, (0 : ℝ)) ∈ C := ⟨subset_closure hxE, le_rfl, hs.le⟩
  have hlx : l (x, (0 : ℝ)) = a := by
    have hh := hlB ⟨(x,0), Or.inl ⟨subset_closure hxE, rfl⟩⟩
    change l (x,0) = g (x,0) at hh
    simpa [g] using hh
  have htend : Tendsto (fun t : ℝ => (x,t)) (𝓝[>] (0 : ℝ)) (𝓝[C] (x, 0)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact (continuous_const.prodMk continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT hs] with t ht
      exact ⟨subset_closure hxE, ht.1.le, ht.2.le⟩
  refine ⟨l, by simpa only [Function.comp_def, hlx] using (hlC _ hxC).tendsto.comp htend, ?_⟩
  intro ψ hψ t ht
  have hbc : (x,t) ∈ Q := ⟨hxE, ht⟩
  apply Analysis.Comparison.le_lowerRegularization_of_continuousOn (D ×ˢ Ioi b) Q
    ((spatialBox_isOpen lo hi).prod isOpen_Ioo) (subset_closure.trans hfit) _ l
    (hlCl.mono subset_closure) _ _ hbc
  intro y hy
  apply le_iInf
  intro w
  refine w.property.1.2.2.2 lo hi 0 s hlo hs hfit l hlCl
    ⟨hlCl.mono subset_closure, hlQ⟩ ?_ y hy
  intro z hz
  have hzU := hfit (comparisonBoundary_subset_closure_box lo hi 0 s hs hz)
  have heq : l z = g z := hlB ⟨z, hz⟩
  rw [heq]
  rcases hz with hz | hz
  · have hzt : z.2 = 0 := hz.2
    have hgz : g z ≤ a := by
      dsimp [g]
      exact mul_le_of_le_one_right ha
        (max_le (sub_le_self _ (div_nonneg dist_nonneg hρ.le)) zero_le_one)
    exact (EReal.coe_le_coe_iff.mpr (hgz.trans (by
      have hh := hψ z.1 (hEF hz.1)
      simpa only [← hzt] using hh))).trans (w.property.2 z hzU).2
  · have hzE : z.1 ∉ E := ((spatialBox_isOpen lo hi).frontier_eq ▸ hz.1).2
    have hzDist : ρ ≤ dist z.1 x := le_of_not_gt (by simpa [hE, Metric.mem_ball] using hzE)
    have hgz : g z = 0 := by
      dsimp [g]
      rw [max_eq_right (sub_nonpos.mpr ((le_div_iff₀ hρ).mpr (by simpa using hzDist))), mul_zero]
    rw [hgz, EReal.coe_zero]
    exact (w.property.2 z hzU).1

/-- Pointwise trace convergence for a bounded family gives the spatial `L²` trace. -/
private theorem slice_norm_limit {n : ℕ} {μ : Measure (Space n)} [IsFiniteMeasure μ]
    {l : Filter ℝ} [l.IsCountablyGenerated] {f : ℝ → Space n → ℝ} {g : Space n → ℝ}
    {a : ℝ} (hfg : ∀ᶠ t in l, AEMeasurable (fun x => f t x - g x) μ)
    (hbound : ∀ᶠ t in l, ∀ᵐ x ∂μ, f t x ∈ Icc 0 a ∧ g x ∈ Icc 0 a)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun t => f t x) l (𝓝 (g x))) :
    Tendsto (fun t => eLpNorm (fun x => f t x - g x) 2 μ) l (𝓝 0) := by
  let c := (ENNReal.ofReal a) ^ (2 : ℝ)
  have hc : c ≠ ⊤ := by
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  have hpw : Continuous (fun x : ℝ => ‖x‖ₑ ^ (2 : ℝ)) :=
    ENNReal.continuous_rpow_const.comp continuous_enorm
  have H := tendsto_lintegral_filter_of_dominated_convergence' (μ := μ)
    (F := fun t x => ‖f t x - g x‖ₑ ^ (2 : ℝ)) (f := fun _ => 0) (fun _ => c)
    (hfg.mono fun t ht => hpw.measurable.comp_aemeasurable ht) ?_ ?_ ?_
  · rw [lintegral_zero] at H
    have hpow : Tendsto (fun t => (∫⁻ x, ‖f t x - g x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ))
        l (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        using (ENNReal.continuous_rpow_const (y := 1 / 2)).continuousAt.tendsto.comp H
    refine hpow.congr' ?_
    filter_upwards [hfg] with t ht
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) ht.aestronglyMeasurable, ENNReal.toReal_ofNat]
  · filter_upwards [hbound] with t ht
    filter_upwards [ht] with x hx
    apply ENNReal.rpow_le_rpow _ (by norm_num)
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (abs_le.mpr ⟨by linarith [hx.1.1, hx.2.2],
      by linarith [hx.1.2, hx.2.1]⟩)
  · rw [lintegral_const]
    exact ENNReal.mul_ne_top hc (measure_ne_top μ _)
  · filter_upwards [hlim] with x hx
    simpa [Function.comp_def] using hpw.continuousAt.tendsto.comp (hx.sub_const (g x))

private theorem time_section_continuousAt {n : ℕ} {V : Set (Space n × ℝ)} (hV : IsOpen V)
    {v : Space n × ℝ → ℝ} (hv : ContinuousOn v V) {x : Space n} {t : ℝ}
    (hxt : (x,t) ∈ V) : ContinuousAt (fun s : ℝ => v (x,s)) t :=
  ((hv _ hxt).continuousAt (hV.mem_nhds hxt)).comp
    ((continuous_const.prodMk continuous_id).continuousAt : ContinuousAt (fun s : ℝ => (x,s)) t)

set_option linter.unusedVariables false in
/-- Identify the past and both one-sided traces of the literal slice reductions. -/
theorem _root_.PParabolic.Coefficient.Internal.slice_trace_identification
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Θ : PerronDomain n) (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier)
    (a : ℝ) (ha : 0 < a) (j : {j : ℕ // 0 < j}) :
    let d := CapacityDatum.ofBall (potentialTestData p Θ.carrier Θ.isOpen a ha j.val);
    ∃ (old pure mixed : Space n × ℝ → ℝ),
      (∀ z : continuation d.domain d.bottom, old z.val = compactPotential hn p hp ν Λ ν₁ A
        (CapacityDatum.ofBall (potentialTestData p Θ.carrier Θ.isOpen a ha j.val)) z) ∧
      (∀ z : continuation d.domain d.bottom, pure z.val = compactPotential hn p hp ν Λ ν₁ A
        (CapacityDatum.ofBall (receivingSliceData p Θ.carrier Θ.isOpen a ha j)) z) ∧
      (∀ z : continuation d.domain d.bottom, mixed z.val = compactPotential hn p hp ν Λ ν₁ A
        (CapacityDatum.ofBall (receivingUnionData p Θ.carrier Θ.isOpen a ha j)) z) ∧
      (∀ z ∈ d.domain.carrier ×ˢ Ioo d.bottom 0, pure z = 0 ∧ mixed z = old z) ∧
      let l := fun x => old (x,0);
      let raised := fun x => if x ∈ closure (euclideanBall (n := n) (receivingRadius p j))
        then a else l x;
      Tendsto (fun t : ℝ => eLpNorm (fun x => mixed (x,t) - l x) 2
        (volume.restrict d.domain.carrier)) (𝓝[<] (0 : ℝ)) (𝓝 0) ∧
      Tendsto (fun t : ℝ => eLpNorm (fun x => mixed (x,t) - raised x) 2
        (volume.restrict d.domain.carrier)) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      Tendsto (fun t : ℝ => eLpNorm (fun x => pure (x,t)) 2
        (volume.restrict d.domain.carrier)) (𝓝[<] (0 : ℝ)) (𝓝 0) ∧
      Tendsto (fun t : ℝ => eLpNorm
        (fun x => pure (x,t) - (euclideanBall (n := n) (receivingRadius p j)).indicator (fun _ => a) x)
        2 (volume.restrict d.domain.carrier)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  classical
  intro d
  let e := Coefficient.CapacityDatum.ofBall (receivingSliceData p Θ.carrier Θ.isOpen a ha j)
  let f := Coefficient.CapacityDatum.ofBall (receivingUnionData p Θ.carrier Θ.isOpen a ha j)
  let s := intrinsicTime j.val
  let D := d.domain.carrier
  let U := continuation d.domain d.bottom
  let B := euclideanBall (n := n) (receivingRadius p j)
  let S := closure B ×ˢ ({0} : Set ℝ)
  let φ := d.compactSet.indicator (fun _ => a)
  let ψ := e.compactSet.indicator (fun _ => a)
  let χ := f.compactSet.indicator (fun _ => a)
  have hs : 0 < s := by dsimp [s, intrinsicTime]; positivity
  have hD : IsOpen D := d.domain.isOpen
  have hU : IsOpen U := isOpen_continuation _ _
  have hB : IsOpen B := Analysis.isOpen_euclideanBall _
  have hS : e.compactSet = S := rfl
  have hF : f.compactSet = d.compactSet ∪ S := rfl
  obtain ⟨_, _, _, _, hSliceIn, _, hPast, _, _, _, _, _, _, _, _⟩ :=
    receiving_geometry p Θ.carrier Θ.isOpen a ha j
  have hBD : closure B ⊆ D := fun x hx =>
    (hSliceIn (show (x,(0:ℝ)) ∈ S from ⟨hx, rfl⟩)).1
  have hb : d.bottom < 0 := by change -5 * s < 0; linarith
  have hKtime {z} (hz : z ∈ d.compactSet) : z.2 ≤ -2 * s := hPast hz
  have hStime {z : Space n × ℝ} (hz : z ∈ S) : z.2 = 0 := hz.2
  obtain ⟨old, _, hOld, _, _, _, hOldC⟩ :=
    Internal.compactBalayageOffSupport hn p hp ν Λ ν₁ A d
  obtain ⟨pure, _, hPure, _, _, _, hPureC⟩ :=
    Internal.compactBalayageOffSupport hn p hp ν Λ ν₁ A e
  obtain ⟨mixed, _, hMixed, _, _, _, hMixedC⟩ :=
    Internal.compactBalayageOffSupport hn p hp ν Λ ν₁ A f
  have hPastEq (z : Space n × ℝ) (hz : z ∈ D ×ˢ Ioo d.bottom 0) :
      pure z = 0 ∧ mixed z = old z := by
    have hzU : z ∈ U := ⟨hz.1, hz.2.1⟩
    obtain ⟨τ, hτ, hτ0⟩ := exists_between (max_lt hz.2.2 (by linarith : -2 * s < 0))
    have hzτ := (le_max_left z.2 (-2*s)).trans_lt hτ
    have hτpast := (le_max_right z.2 (-2*s)).trans_lt hτ
    have hNoSlice {y : Space n × ℝ} (hy : y.2 < 0) : y ∉ S :=
      fun hyS => hy.ne (hStime hyS)
    have hM : (mixed z : EReal) =
        lowerRegularization U (Internal.pointwiseReduction p A U χ) z := (hMixed ⟨z, hzU⟩).1
    have hP : (pure z : EReal) =
        lowerRegularization U (Internal.pointwiseReduction p A U ψ) z := (hPure ⟨z, hzU⟩).1
    have hO : (old z : EReal) =
        lowerRegularization U (Internal.pointwiseReduction p A U φ) z := (hOld ⟨z, hzU⟩).1
    have hbeforeP (y : Space n × ℝ) (_ : y ∈ U) (hy : y.2 < τ) : ψ y = 0 :=
      indicator_of_notMem (show y ∉ e.compactSet from hS ▸ hNoSlice (hy.trans hτ0)) (fun _ => a)
    have hzeroP (y : Space n × ℝ) (_ : y ∈ U) (hy : y.2 = τ) : ψ y = 0 :=
      indicator_of_notMem (show y ∉ e.compactSet from hS ▸ hNoSlice (hy ▸ hτ0)) _
    have hPM := before_slice_reduction hn p hp ν Λ ν₁ A hU (ψ := fun _ => 0) (χ := ψ)
      ha.le (fun _ _ => indicator_le_self' (fun _ _ => ha.le) _)
      hbeforeP hzeroP hzU hzτ
    have hbeforeM (y : Space n × ℝ) (_ : y ∈ U) (hy : y.2 < τ) : χ y = φ y := by
      have hyS := hNoSlice (hy.trans hτ0)
      by_cases hyK : y ∈ d.compactSet <;> simp [χ, φ, hF, hyK, hyS]
    have hzeroM (y : Space n × ℝ) (_ : y ∈ U) (hy : y.2 = τ) : χ y = 0 := by
      have hyS := hNoSlice (hy ▸ hτ0)
      have hyK : y ∉ d.compactSet := fun hyK => (hKtime hyK).not_gt (hy ▸ hτpast)
      simp [χ, hF, hyS, hyK]
    have hMO := before_slice_reduction hn p hp ν Λ ν₁ A hU (ψ := φ) (χ := χ)
      ha.le (fun _ _ => indicator_le_self' (fun _ _ => ha.le) _)
      hbeforeM hzeroM hzU hzτ
    have hOM : (old z : EReal) ≤ (mixed z : EReal) := by
      rw [hO, hM]
      refine Analysis.Comparison.lowerRegularization_mono_on U _ _ (fun y _ => ?_) z
      apply Internal.pointwiseReduction_mono
      intro x _
      by_cases hx : x ∈ d.compactSet
      · simp [φ, χ, hF, hx]
      · rw [show φ x = 0 from indicator_of_notMem hx _]
        exact indicator_nonneg (fun _ _ => ha.le) _
    have h0 := (Internal.realConstants hn p hp ν Λ ν₁ A U hU 0).2.1
    let zeroMajorant : Internal.pointwiseMajorants p A U (fun _ => 0) :=
      ⟨fun _ => 0, by simpa only [EReal.coe_zero] using h0.2, by simp⟩
    have hpz : (pure z : EReal) ≤ 0 := by
      rw [hP]
      exact hPM.trans ((lowerRegularization_is_lsc_envelope U hU _).2.1 z hzU |>.trans
        (iInf_le (fun w : Internal.pointwiseMajorants p A U (fun _ => 0) => w.val z) zeroMajorant))
    exact ⟨le_antisymm (EReal.coe_nonpos.mp hpz) (hPure ⟨z, hzU⟩).2.1,
      le_antisymm (EReal.coe_le_coe_iff.mp (hM.trans_le (hMO.trans_eq hO.symm)))
        (EReal.coe_le_coe_iff.mp hOM)⟩
  refine ⟨old, pure, mixed,
    congrFun ((compactPotential_characterization hn p hp ν Λ ν₁ A d _).mp hOld),
    congrFun ((compactPotential_characterization hn p hp ν Λ ν₁ A e _).mp hPure),
    congrFun ((compactPotential_characterization hn p hp ν Λ ν₁ A f _).mp hMixed), hPastEq, ?_⟩
  let l := fun x : Space n => old (x,0)
  let raised := fun x : Space n => if x ∈ closure B then a else l x
  let jump := B.indicator (fun _ => a)
  let μ : Measure (Space n) := volume.restrict D
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    ((measure_mono (μ := volume) (subset_closure : D ⊆ closure D)).trans_lt
      (Analysis.isBounded_euclideanBall (n := n) (2 * potentialScale p j.val)).isCompact_closure.measure_lt_top).ne
  have hNeg (t : ℝ) (ht : t ∈ Ioo (-s) 0) : t ∈ Ioo d.bottom 0 := by
    refine ⟨?_, ht.2⟩
    change -5 * s < t
    linarith [ht.1]
  have hRoom {x : Space n} (hx : x ∈ D) {t : ℝ} (ht : -s < t) : (x,t) ∈ U := by
    refine ⟨hx, ?_⟩
    change -5 * s < t
    linarith
  have hOldRoom : D ×ˢ Ioi (-s) ⊆ U \ d.compactSet := by
    intro z hz
    have ht : -s < z.2 := hz.2
    exact ⟨hRoom hz.1 ht, fun hzK => by linarith [hKtime hzK]⟩
  have hFuture {x : Space n} {t : ℝ} (hx : x ∈ D) (ht : 0 < t) :
      (x,t) ∈ U ∧ (x,t) ∉ f.compactSet := by
    refine ⟨hRoom hx (by linarith), ?_⟩
    rw [hF]
    rintro (hzK | hzS)
    · have h := hKtime hzK
      change t ≤ -2 * s at h
      linarith
    · exact ht.ne' (hStime hzS)
  have hSsub : e.compactSet ⊆ f.compactSet := by rw [hS, hF]; exact subset_union_right
  have hOldSlice {t : ℝ} (ht : -s < t) : ContinuousOn (fun x => old (x,t)) D :=
    hOldC.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun x hx => hOldRoom ⟨hx, ht⟩)
  have hOldAt (x : Space n) (hx : x ∈ D) : ContinuousAt (fun t : ℝ => old (x,t)) 0 :=
    time_section_continuousAt (isOpen_continuation _ _ |>.sdiff d.isCompact.isClosed) hOldC
      (hOldRoom ⟨hx, neg_lt_zero.mpr hs⟩)
  have hPosMixed {t : ℝ} (ht : 0 < t) : ContinuousOn (fun x => mixed (x,t)) D :=
    hMixedC.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun x hx => hFuture hx ht)
  have hPosPure {t : ℝ} (ht : 0 < t) : ContinuousOn (fun x => pure (x,t)) D :=
    hPureC.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun x hx => ⟨(hFuture hx ht).1, fun h => (hFuture hx ht).2 (hSsub h)⟩)
  have hLeftM (x : Space n) (hx : x ∈ D) :
      Tendsto (fun t : ℝ => mixed (x,t)) (𝓝[<] 0) (𝓝 (l x)) := by
    apply ((hOldAt x hx).tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr hs)] with t ht
    exact (hPastEq (x,t) ⟨hx, hNeg t ht⟩).2.symm
  have hLeftP (x : Space n) (hx : x ∈ D) :
      Tendsto (fun t : ℝ => pure (x,t)) (𝓝[<] 0) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr hs)] with t ht
    exact (hPastEq (x,t) ⟨hx, hNeg t ht⟩).1.symm
  have hRightOutside (x : Space n) (hx : x ∈ D) (hxB : x ∉ closure B) :
      Tendsto (fun t : ℝ => mixed (x,t)) (𝓝[>] 0) (𝓝 (l x)) ∧
        Tendsto (fun t : ℝ => pure (x,t)) (𝓝[>] 0) (𝓝 0) := by
    have hzK : (x,(0:ℝ)) ∉ f.compactSet := by
      rw [hF]
      rintro (hzK | hzS)
      · have ht := hKtime hzK
        change 0 ≤ -2 * s at ht
        linarith
      · exact hxB hzS.1
    have hma := time_section_continuousAt ((isOpen_continuation f.domain f.bottom).sdiff
      f.isCompact.isClosed) hMixedC (x := x) (t := 0) ⟨⟨hx, hb⟩, hzK⟩
    have hpa := time_section_continuousAt ((isOpen_continuation e.domain e.bottom).sdiff
      e.isCompact.isClosed) hPureC (x := x) (t := 0)
        ⟨⟨hx, hb⟩, fun h => hzK (hSsub h)⟩
    have hmz := tendsto_nhds_unique (hma.tendsto.mono_left nhdsWithin_le_nhds) (hLeftM x hx)
    have hpz := tendsto_nhds_unique (hpa.tendsto.mono_left nhdsWithin_le_nhds) (hLeftP x hx)
    constructor
    · rw [← hmz]
      exact hma.tendsto.mono_left nhdsWithin_le_nhds
    · have hpos : Tendsto (fun t : ℝ => pure (x,t)) (𝓝[>] 0) (𝓝 (pure (x,0))) :=
        hpa.tendsto.mono_left nhdsWithin_le_nhds
      simpa only [hpz] using hpos
  have hRightInside (x : Space n) (hx : x ∈ B) :
      Tendsto (fun t : ℝ => mixed (x,t)) (𝓝[>] 0) (𝓝 a) ∧
        Tendsto (fun t : ℝ => pure (x,t)) (𝓝[>] 0) (𝓝 a) := by
    obtain ⟨v, hv, hcomparison⟩ :=
      slice_lower_comparator hn p hp ν Λ ν₁ A hb hs ha.le hB (subset_closure.trans hBD) hx
    have hSlice (y : Space n) (hy : y ∈ B) : (y,(0:ℝ)) ∈ S :=
      ⟨subset_closure hy, rfl⟩
    have hmψ (y : Space n) (hy : y ∈ B) : a ≤ χ (y,0) := by
      exact (indicator_of_mem (show (y,(0:ℝ)) ∈ f.compactSet from hF ▸ Or.inr (hSlice y hy)) (fun _ => a)).ge
    have hpψ (y : Space n) (hy : y ∈ B) : a ≤ ψ (y,0) := by
      exact (indicator_of_mem (show (y,(0:ℝ)) ∈ e.compactSet from hS ▸ hSlice y hy) (fun _ => a)).ge
    have hlim (u : Space n × ℝ → ℝ) (ω : Space n × ℝ → ℝ)
        (hω : ∀ y ∈ B, a ≤ ω (y,0))
        (hu : ∀ z : U, (u z.val : EReal) = lowerRegularization U
          (Internal.pointwiseReduction p A U ω) z.val ∧ u z.val ∈ Icc 0 a) :
        Tendsto (fun t : ℝ => u (x,t)) (𝓝[>] 0) (𝓝 a) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hv tendsto_const_nhds
      all_goals filter_upwards [Ioo_mem_nhdsGT hs] with t ht
      · have hh := hu ⟨(x,t), ⟨hBD (subset_closure hx), hb.trans ht.1⟩⟩
        exact EReal.coe_le_coe_iff.mp ((hcomparison ω hω t ht).trans_eq hh.1.symm)
      · exact (hu ⟨(x,t), ⟨hBD (subset_closure hx), hb.trans ht.1⟩⟩).2.2
    exact ⟨hlim mixed χ hmψ hMixed, hlim pure ψ hpψ hPure⟩
  have hBallClosure {x : Space n} (hx : x ∈ closure B) : spatialLength x ≤ receivingRadius p j :=
    closure_minimal (fun _ hx => (show spatialLength _ < _ from hx).le)
      (isClosed_le Analysis.continuous_spatialLength continuous_const) hx
  have hSphere : ∀ᵐ x ∂μ, spatialLength x ≠ receivingRadius p j := by
    apply ae_mono Measure.restrict_le_self
    exact ae_iff.mpr (by simpa only [not_not, sub_zero] using
      Analysis.volume_spatialLength_levelSet_eq_zero hn (0 : Space n) (receivingRadius p j))
  have hDae : ∀ᵐ x ∂μ, x ∈ D := ae_restrict_mem hD.measurableSet
  have hLBound (x : Space n) (hx : x ∈ D) : l x ∈ Icc 0 a := (hOld ⟨(x,0), ⟨hx,hb⟩⟩).2
  have hLMeas : AEMeasurable l μ := (hOldSlice (neg_lt_zero.mpr hs)).aemeasurable hD.measurableSet
  have hRMeas : AEMeasurable raised μ := by
    obtain ⟨g, hg, heg⟩ := hLMeas
    refine ⟨(closure B).piecewise (fun _ => a) g,
      measurable_const.piecewise isClosed_closure.measurableSet hg, ?_⟩
    filter_upwards [heg] with x hx
    by_cases h : x ∈ closure B <;> simp [raised, h, hx]
  have hJMeas : AEMeasurable jump μ :=
    (measurable_const.indicator hB.measurableSet).aemeasurable
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply slice_norm_limit (a := a)
    · filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr hs)] with t ht
      refine (((hOldSlice ht.1).aemeasurable hD.measurableSet).sub hLMeas).congr ?_
      filter_upwards [hDae] with x hx
      rw [(hPastEq (x,t) ⟨hx, hNeg t ht⟩).2]
      rfl
    · filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr hs)] with t ht
      exact hDae.mono fun x hx => ⟨(hMixed ⟨(x,t), hRoom hx ht.1⟩).2, hLBound x hx⟩
    · exact hDae.mono hLeftM
  · change Tendsto (fun t : ℝ => eLpNorm (fun x => mixed (x,t) - raised x) 2 μ) _ _
    apply slice_norm_limit (a := a)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact ((hPosMixed ht).aemeasurable hD.measurableSet).sub hRMeas
    · filter_upwards [self_mem_nhdsWithin] with t ht
      filter_upwards [hDae] with x hx
      exact ⟨(hMixed ⟨(x,t), (hFuture hx ht).1⟩).2, by
        by_cases hxB : x ∈ closure B <;> simp [raised, hxB, ha.le, hLBound x hx]⟩
    · filter_upwards [hDae, hSphere] with x hx hxs
      by_cases hxB : x ∈ closure B
      · have hxb : x ∈ B := (hBallClosure hxB).lt_of_ne hxs
        simpa [raised, hxB] using (hRightInside x hxb).1
      · simpa [raised, hxB] using (hRightOutside x hx hxB).1
  · apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr hs)] with t ht
    rw [← (show eLpNorm (fun _ : Space n => (0 : ℝ)) 2 μ = 0 from eLpNorm_zero')]
    exact eLpNorm_congr_ae (hDae.mono fun x hx => (hPastEq (x,t) ⟨hx, hNeg t ht⟩).1.symm)
  · change Tendsto (fun t : ℝ => eLpNorm (fun x => pure (x,t) - jump x) 2 μ) _ _
    apply slice_norm_limit (a := a)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact ((hPosPure ht).aemeasurable hD.measurableSet).sub hJMeas
    · filter_upwards [self_mem_nhdsWithin] with t ht
      filter_upwards [hDae] with x hx
      exact ⟨(hPure ⟨(x,t), (hFuture hx ht).1⟩).2, by
        by_cases hxB : x ∈ B <;> simp [jump, hxB, ha.le]⟩
    · filter_upwards [hDae, hSphere] with x hx hxs
      by_cases hxB : x ∈ B
      · simpa [jump, hxB] using (hRightInside x hxB).2
      · have hxc : x ∉ closure B := fun h => hxB ((hBallClosure h).lt_of_ne hxs)
        simpa [jump, hxB] using (hRightOutside x hx hxc).2

end SliceTrace

set_option linter.unusedVariables false in
/-- Uniform radial and dyadic separation fit the next closed reference cylinder
inside the preceding open receiver. -/
theorem _root_.PParabolic.Coefficient.Internal.structural_closed_cylinder_fit
    {n : ℕ} (L b cMinus cPlus : ℝ) (hL : 0 < L) (hb : 0 < b)
    (hMinus : 0 < cMinus) (hPlus : 0 < cPlus) :
    ∃ (sep : ℝ) (m : ℕ), 1 < sep ∧ 0 < m ∧
      ∀ (rj rk : ℝ) (hrj : 0 < rj) (hrk : 0 < rk) (j k : {j : ℕ // 0 < j}),
        rk ≤ rj / sep → m ≤ k.val - j.val →
        closure (euclideanBall (n := n) (8 * L * rk) ×ˢ
          Ioo (-5 * intrinsicTime k.val) (intrinsicTime k.val)) ⊆
        euclideanBall (b * rj) ×ˢ Ioo (-cMinus * intrinsicTime j.val)
          (cPlus * intrinsicTime j.val) := by
  let sep : ℝ := max 2 (16 * L / b)
  have hsep : 1 < sep := (by norm_num : (1 : ℝ) < 2).trans_le (le_max_left _ _)
  have hsep_b : 16 * L ≤ sep * b := (div_le_iff₀ hb).mp (le_max_right _ _)
  have hhalf : 8 * L / sep ≤ b / 2 := by
    apply (div_le_iff₀ (zero_lt_one.trans hsep)).2
    linarith only [hsep_b]
  have hlimit : Tendsto (fun m : ℕ => (2 : ℝ)⁻¹ ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    (hlimit.eventually (gt_mem_nhds (lt_min (div_pos hMinus (by norm_num : (0 : ℝ) < 5)) hPlus)))
  let m := M + 1
  have hm : 0 < m := Nat.succ_pos M
  have hclock := hM m (Nat.le_succ M)
  have htMinus : 5 * (2 : ℝ)⁻¹ ^ m < cMinus := by
    simpa only [mul_comm] using
      (lt_div_iff₀ (by norm_num : (0 : ℝ) < 5)).mp (hclock.trans_le (min_le_left _ _))
  refine ⟨sep, m, hsep, hm, ?_⟩
  intro rj rk hrj _ j k hrad hgap
  have hspace : 8 * L * rk < b * rj := calc
    _ ≤ 8 * L * (rj / sep) := mul_le_mul_of_nonneg_left hrad (by positivity)
    _ = (8 * L / sep) * rj := by ring
    _ ≤ (b / 2) * rj := mul_le_mul_of_nonneg_right hhalf hrj.le
    _ < _ := mul_lt_mul_of_pos_right (half_lt_self hb) hrj
  exact closure_intrinsicCylinder_subset_receiver L b cMinus cPlus rj rk hspace hm hgap
    htMinus (hclock.trans_le (min_le_right _ _))

private abbrev unitCylinder (n : ℕ) : Set (Space n × ℝ) :=
  euclideanBall 2 ×ˢ Ioo (-2 : ℝ) 2

private theorem isOpen_ball_at {n : ℕ} (x : Space n) (r : ℝ) :
    IsOpen (ballAt x r) :=
  isOpen_lt (Analysis.continuous_spatialLength.comp (continuous_id.sub continuous_const))
    continuous_const

private theorem exists_starting_radius {n : ℕ} (p : Exponent) (K : ℝ)
    (y : unitCylinder n) :
    ∃ r : ℝ, 0 < r ∧ closure (ballAt y.val.1 (8 * r)) ×ˢ
      Icc (y.val.2 - K * r ^ p.val) (y.val.2 + K * r ^ p.val) ⊆ unitCylinder n := by
  let a := 2 - spatialLength y.val.1
  let b := min (y.val.2 - (-2)) (2 - y.val.2)
  have ha : 0 < a := sub_pos.mpr y.property.1
  have hb : 0 < b := lt_min (sub_pos.mpr y.property.2.1) (sub_pos.mpr y.property.2.2)
  have hcontinuous : Continuous (fun r : ℝ => K * r ^ p.val) :=
    (Real.continuous_rpow_const p.pos.le).const_mul _
  have hnear : ∀ᶠ r in 𝓝 (0 : ℝ), K * r ^ p.val < b :=
    hcontinuous.continuousAt (gt_mem_nhds (by simpa [Real.zero_rpow p.pos.ne'] using hb))
  obtain ⟨δ, hδ, hδroom⟩ := Metric.eventually_nhds_iff.mp hnear
  let r := min (a / 8) δ / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hra : 8 * r < a := by
    have := min_le_left (a / 8) δ
    dsimp [r]
    linarith
  have hrδ : r < δ := by
    have := min_le_right (a / 8) δ
    dsimp [r]
    linarith
  have htime := hδroom (show dist r 0 < δ by simpa [Real.dist_eq, abs_of_pos hr] using hrδ)
  refine ⟨r, hr, ?_⟩
  intro z hz
  have hclosed : IsClosed {x : Space n | spatialLength (x - y.val.1) ≤ 8 * r} :=
    isClosed_le (Analysis.continuous_spatialLength.comp (continuous_id.sub continuous_const))
      continuous_const
  have hdist : spatialLength (z.1 - y.val.1) ≤ 8 * r :=
    closure_minimal (fun x hx => (show spatialLength (x - y.val.1) < 8 * r from hx).le)
      hclosed hz.1
  have htri : spatialLength z.1 ≤ spatialLength (z.1 - y.val.1) + spatialLength y.val.1 := by
    simpa only [Analysis.dist_ofVec_eq_spatialLength, sub_zero] using
      dist_triangle (HilbertVec.ofVec z.1) (HilbertVec.ofVec y.val.1)
        (HilbertVec.ofVec (0 : Space n))
  refine ⟨?_, ?_⟩
  · change spatialLength z.1 < 2
    dsimp [a] at hra
    linarith
  · have hlo := htime.trans_le (min_le_left (y.val.2 - (-2)) (2 - y.val.2))
    have hhi := htime.trans_le (min_le_right (y.val.2 - (-2)) (2 - y.val.2))
    change -2 < z.2 ∧ z.2 < 2
    exact ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩

private theorem geometric_bound {d r σ θ α : ℝ}
    (hd : 0 < d) (hr : 0 < r) (hσ : 0 < σ) (hσ₁ : σ < 1)
    (hα : 0 < α) (hpower : σ ^ α = θ) (w : ℝ)
    (hunit : w ≤ 1) (hsmall : ∀ j : ℕ, d < r * σ ^ j → w ≤ θ ^ j) :
    w ≤ ((r * σ) ^ α)⁻¹ * d ^ α := by
  have hbase : 0 < (r * σ) ^ α := Real.rpow_pos_of_pos (mul_pos hr hσ) _
  rw [← div_eq_inv_mul, le_div_iff₀ hbase]
  by_cases hlarge : r ≤ d
  · calc
      w * (r * σ) ^ α ≤ 1 * (r * σ) ^ α := mul_le_mul_of_nonneg_right hunit hbase.le
      _ = (r * σ) ^ α := one_mul _
      _ ≤ d ^ α := Real.rpow_le_rpow (mul_nonneg hr.le hσ.le)
        ((mul_le_of_le_one_right hr.le hσ₁.le).trans hlarge) hα.le
  · have hlim : Tendsto (fun j : ℕ => r * σ ^ j) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hσ.le hσ₁).const_mul r
    have hex : ∃ j : ℕ, r * σ ^ j ≤ d :=
      ((hlim.eventually (gt_mem_nhds hd)).mono fun _ hj => hj.le).exists
    have hfind := Nat.find_spec hex
    cases hj : Nat.find hex with
    | zero =>
        rw [hj, pow_zero, mul_one] at hfind
        exact (hlarge hfind).elim
    | succ j =>
        have hjlt : j < Nat.find hex := by rw [hj]; exact Nat.lt_succ_self j
        have hprev : d < r * σ ^ j := lt_of_not_ge (Nat.find_min hex hjlt)
        rw [hj] at hfind
        have hpowj : (σ ^ j) ^ α = θ ^ j := by
          calc
            (σ ^ j) ^ α = (σ ^ (j : ℝ)) ^ α := by rw [Real.rpow_natCast]
            _ = (σ ^ α) ^ (j : ℝ) := by
              rw [← Real.rpow_mul hσ.le, ← Real.rpow_mul hσ.le, mul_comm (j : ℝ) α]
            _ = θ ^ j := by rw [hpower, Real.rpow_natCast]
        have hpow : θ ^ j * (r * σ) ^ α = (r * σ ^ (j + 1)) ^ α := by
          rw [pow_succ, ← mul_assoc, mul_right_comm r, Real.mul_rpow (mul_nonneg hr.le hσ.le)
            (pow_nonneg hσ.le j), hpowj, mul_comm]
        calc
          w * (r * σ) ^ α ≤ θ ^ j * (r * σ) ^ α :=
            mul_le_mul_of_nonneg_right (hsmall j hprev) hbase.le
          _ = (r * σ ^ (j + 1)) ^ α := hpow
          _ ≤ d ^ α := Real.rpow_le_rpow (mul_nonneg hr.le (pow_nonneg hσ.le _)) hfind hα.le

private theorem pointwise_interval {n : ℕ} {S U : Set (Space n × ℝ)} (hS : IsOpen S)
    (hSU : S ⊆ U) {u v : Space n × ℝ → ℝ} (hv : ContinuousOn v U)
    (hvu : v =ᵐ[volume.restrict U] u) {a b : ℝ}
    (hbound : ∀ᵐ z ∂volume.restrict S, a ≤ u z ∧ u z ≤ b) :
    ∀ z ∈ S, a ≤ v z ∧ v z ≤ b :=
  Regularity.Internal.eqOn_overlap_and_bounds_of_continuous_representatives.2.1
    S u v a b hS (hv.mono hSU) (ae_restrict_of_ae_restrict_of_subset hSU hvu) hbound

/-- The receiving Hölder estimate follows from a structural fixed-top iteration. -/
private theorem holder_of_fixed_top {n : ℕ} (p : Exponent) (ν Λ : ℝ)
    (hprovider : 0 < ν → 0 < Λ → ∃ β θ σ χ K : ℝ, θ ∈ Ioo 0 1 ∧ 0 < K ∧
      0 < σ ∧ 8 * σ < 1 ∧ θ ^ (2 - p.val) * σ ^ p.val < min β (1/2 : ℝ) ∧
      Continuity.Internal.IterationEstimate n p ν Λ K β θ σ χ) :
    ∃ (C α : ℝ), 0 < C ∧ 0 < α ∧
      ∀ (A : StructureOperator n) [IsPStructure p ν Λ A] (u : Space n × ℝ → ℝ),
        PParabolic.Coefficient.IsWeakSolution p A (euclideanBall (n := n) 2 ×ˢ Ioo (-2 : ℝ) 2) u →
        (∀ᵐ z ∂volume.restrict (euclideanBall (n := n) 2 ×ˢ Ioo (-2 : ℝ) 2), u z ∈ Icc 0 1) →
        ∃ v : Space n × ℝ → ℝ,
          ContinuousOn v (euclideanBall (n := n) 2 ×ˢ Ioo (-2 : ℝ) 2) ∧
          v =ᵐ[volume.restrict (euclideanBall (n := n) 2 ×ˢ Ioo (-2 : ℝ) 2)] u ∧
          ∀ x ∈ euclideanBall (n := n) 1, |v (x,0) - v (0,0)| ≤ C * spatialLength x ^ α := by
  classical
  by_cases hstruct : 0 < ν ∧ 0 < Λ
  · obtain ⟨β, θ, σ, χ, K, hθ, hK, hσ, hσ₈, hscale, hiter⟩ :=
      hprovider hstruct.1 hstruct.2
    let U := unitCylinder n
    have hU : IsOpen U := (Analysis.isOpen_euclideanBall 2).prod isOpen_Ioo
    let o : U := ⟨(0,0), by
      constructor
      · change spatialLength (0 : Space n) < 2
        simp [Analysis.spatialLength_eq_norm]
      · norm_num⟩
    -- The starting radius uses only the cylinder margins and the structural clock.
    choose r hr hroom using exists_starting_radius p K (n := n)
    have hσ₁ : σ < 1 := by linarith
    let α := Real.log θ / Real.log σ
    have hα : 0 < α := div_pos_of_neg_of_neg (Real.log_neg hθ.1 hθ.2) (Real.log_neg hσ hσ₁)
    have hpower : σ ^ α = θ := by
      rw [Real.rpow_def_of_pos hσ]
      have hlog : Real.log σ * α = Real.log θ := by
        dsimp only [α]
        field_simp [(Real.log_neg hσ hσ₁).ne]
      rw [hlog, Real.exp_log hθ.1]
    refine ⟨((8 * r o * σ) ^ α)⁻¹, α, ?_, hα, ?_⟩
    · exact inv_pos.mpr (Real.rpow_pos_of_pos (mul_pos (mul_pos (by norm_num) (hr o)) hσ) _)
    intro A hA u hu hbounded
    obtain ⟨G, hG⟩ := hu
    let H₀ (y : U) := K * (r y) ^ p.val
    let H (y : U) (j : ℕ) := K * (θ ^ j) ^ (2 - p.val) * (σ ^ j * r y) ^ p.val
    -- Fix the top of each iteration half a stage above the point being estimated.
    let e (y : U) (j : ℕ) := y.val.2 + H y j / 2
    let S (y : U) (j : ℕ) :=
      ballAt y.val.1 (8 * (σ ^ j * r y)) ×ˢ Ioo (e y j - H y j) (e y j)
    have hHpos (y : U) (j : ℕ) : 0 < H y j :=
      mul_pos (mul_pos hK (Real.rpow_pos_of_pos (pow_pos hθ.1 j) _))
        (Real.rpow_pos_of_pos (mul_pos (pow_pos hσ j) (hr y)) _)
    have hHle (y : U) (j : ℕ) : H y j ≤ H₀ y := by
      have hclock : H y j = H₀ y * (θ ^ (2 - p.val) * σ ^ p.val) ^ j := by
        simpa only [H, H₀, mul_one, pow_zero, Real.one_rpow, one_mul] using
          ((hiter (r y) 1 (e y j) y.val.1 (hr y) one_pos).1 j).1
      rw [hclock]
      apply mul_le_of_le_one_right (mul_nonneg hK.le (Real.rpow_nonneg (hr y).le _))
      exact pow_le_one₀
        (mul_nonneg (Real.rpow_nonneg hθ.1.le _) (Real.rpow_nonneg hσ.le _))
        ((hscale.trans_le (min_le_right β (1/2))).le.trans (by norm_num))
    have hStart (y : U) (j : ℕ) :
        closure (ballAt y.val.1 (8 * r y)) ×ˢ Icc (e y j - H₀ y) (e y j) ⊆ U := by
      apply Set.Subset.trans _ (hroom y)
      refine Set.prod_mono Subset.rfl (Icc_subset_Icc ?_ ?_)
      · dsimp [e]
        linarith [hHpos y j]
      · dsimp [e]
        linarith [hHle y j, hHpos y j]
    have hSopen (y : U) (j : ℕ) : IsOpen (S y j) :=
      (isOpen_ball_at _ _).prod isOpen_Ioo
    have hSsub (y : U) (j : ℕ) : S y j ⊆ U := by
      apply Set.Subset.trans _ (hStart y j)
      intro z hz
      refine ⟨subset_closure ?_, ⟨?_, hz.2.2.le⟩⟩
      · exact (show spatialLength (z.1 - y.val.1) < 8 * (σ ^ j * r y) from hz.1).trans_le
          (mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_left (hr y).le (pow_le_one₀ hσ.le hσ₁.le)) (by norm_num))
      · exact (sub_le_sub_left (hHle y j) _).trans hz.2.1.le
    have hTime (y : U) (j : ℕ) : y.val.2 ∈ Ioo (e y j - H y j) (e y j) := by
      change e y j - H y j < y.val.2 ∧ y.val.2 < e y j
      dsimp only [e]
      constructor <;> linarith [hHpos y j]
    have hCenter (y : U) (j : ℕ) : y.val ∈ S y j := by
      refine ⟨?_, hTime y j⟩
      change spatialLength (y.val.1 - y.val.1) < 8 * (σ ^ j * r y)
      simpa [Analysis.spatialLength_eq_norm] using
        mul_pos (by norm_num : (0 : ℝ) < 8) (mul_pos (pow_pos hσ j) (hr y))
    have hInterval (y : U) (j : ℕ) :
        ∃ a : ℝ, ∀ᵐ z ∂volume.restrict (S y j), a ≤ u z ∧ u z ≤ a + θ ^ j := by
      have hinit : ∀ᵐ z ∂volume.restrict
          (ballAt y.val.1 (8 * r y) ×ˢ Ioo (e y j - H₀ y) (e y j)),
          0 ≤ u z ∧ u z ≤ 0 + 1 := by
        refine (ae_restrict_of_ae_restrict_of_subset ?_ hbounded).mono ?_
        · exact fun z hz => hStart y j ⟨subset_closure hz.1, Ioo_subset_Icc_self hz.2⟩
        · exact fun _ hz => ⟨hz.1, by simpa only [zero_add] using hz.2⟩
      obtain ⟨low, _, bad, hbad, hgood⟩ :=
        (hiter (r y) 1 (e y j) y.val.1 (hr y) one_pos).2.2.2 A hA U u G hG
          (by simpa only [H₀, pow_zero, mul_one, Real.one_rpow, one_mul] using hStart y j) 0
          (by simpa only [H₀, pow_zero, mul_one, Real.one_rpow, one_mul] using hinit)
      refine ⟨low j, ?_⟩
      have hae : ∀ᵐ z ∂volume, z ∉ bad := ae_iff.mpr (by simpa using hbad)
      filter_upwards [ae_mono Measure.restrict_le_self hae,
        ae_restrict_mem (hSopen y j).measurableSet] with z hz hmem
      have hmem' : z ∈ ballAt y.val.1 (8 * (σ ^ j * r y)) ×ˢ
          Ioo (e y j - K * (θ ^ j * 1) ^ (2 - p.val) * (σ ^ j * r y) ^ p.val) (e y j) := by
        simpa only [mul_one, S, H] using hmem
      simpa only [mul_one] using (hgood z hz j).1 hmem'
    obtain ⟨v, hv, hvae⟩ := Regularity.exists_continuous_representative_of_ae_interval_bounds
      U hU S hSopen hCenter (fun _ j => θ ^ j)
      (fun _ => tendsto_pow_atTop_nhds_zero_of_lt_one hθ.1.le hθ.2) u
      (fun y j => by
        obtain ⟨a, ha⟩ := hInterval y j
        exact ⟨a, a + θ ^ j, add_sub_cancel_left _ _, ha⟩)
    refine ⟨v, hv, hvae, ?_⟩
    intro x hx
    by_cases hx₀ : x = 0
    · subst x
      simp [Analysis.spatialLength_eq_norm, Real.zero_rpow hα.ne']
    have hd : 0 < spatialLength x := by
      rw [Analysis.spatialLength_eq_norm]
      apply norm_pos_iff.mpr
      intro he
      let E := (HilbertVec.continuousLinearEquivVec n).symm
      exact hx₀ (E.injective (he.trans E.map_zero.symm))
    have hxU : (x, (0 : ℝ)) ∈ U := by
      refine ⟨?_, o.property.2⟩
      exact (show spatialLength x < 1 from hx).trans (by norm_num : (1 : ℝ) < 2)
    have hglobal := pointwise_interval hU Subset.rfl hv hvae hbounded
    refine geometric_bound hd (mul_pos (by norm_num : (0 : ℝ) < 8) (hr o))
      hσ hσ₁ hα hpower _ ?_ ?_
    · rw [abs_le]
      constructor <;> linarith [(hglobal _ hxU).1, (hglobal _ hxU).2,
        (hglobal _ o.property).1, (hglobal _ o.property).2]
    · intro j hj
      have hxS : (x, (0 : ℝ)) ∈ S o j := by
        refine ⟨?_, hTime o j⟩
        change spatialLength (x - 0) < 8 * (σ ^ j * r o)
        simpa only [sub_zero, mul_assoc, mul_comm (σ ^ j) (r o)] using hj
      obtain ⟨a, ha⟩ := hInterval o j
      have hpoint := pointwise_interval (hSopen o j) (hSsub o j) hv hvae ha
      rw [abs_le]
      constructor <;> linarith [(hpoint _ hxS).1, (hpoint _ hxS).2,
        (hpoint _ (hCenter o j)).1, (hpoint _ (hCenter o j)).2]
  · refine ⟨1, 1, zero_lt_one, zero_lt_one, ?_⟩
    intro A hA
    exact (hstruct ⟨hA.ν_pos, hA.Λ_pos⟩).elim


set_option linter.unusedVariables false in
/-- The normalized structural Hölder estimate when the equation is degenerate. -/
theorem _root_.PParabolic.Coefficient.Internal.homogeneous_degenerate_interior_holder
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (hb : 2 < p.val) (ν Λ : ℝ) :
    ∃ (C α : ℝ), 0 < C ∧ 0 < α ∧
      ∀ (A : StructureOperator n) [IsPStructure p ν Λ A] (u : Space n × ℝ → ℝ),
        PParabolic.Coefficient.IsWeakSolution p A (euclideanBall (n := n) 2 ×ˢ Ioo (-2 : ℝ) 2) u →
        (∀ᵐ z ∂volume.restrict (euclideanBall (n := n) 2 ×ˢ Ioo (-2 : ℝ) 2), u z ∈ Icc 0 1) →
        ∃ v : Space n × ℝ → ℝ,
          ContinuousOn v (euclideanBall (n := n) 2 ×ˢ Ioo (-2 : ℝ) 2) ∧
          v =ᵐ[volume.restrict (euclideanBall (n := n) 2 ×ˢ Ioo (-2 : ℝ) 2)] u ∧
          ∀ x ∈ euclideanBall (n := n) 1, |v (x,0) - v (0,0)| ≤ C * spatialLength x ^ α := by
  apply holder_of_fixed_top p ν Λ
  intro hν hΛ
  obtain ⟨_, β, θ, σ, χ, K, ⟨_, _, hθ, _, _⟩,
    ⟨hK, _, hσ, _, hσ₈, hfit, _, _, hiter⟩⟩ :=
    Continuity.exists_degenerate_iteration n hn p hb hν hΛ
  exact ⟨β, θ, σ, χ, K, hθ, hK, hσ, hσ₈, hfit, hiter⟩

set_option linter.unusedVariables false in
/-- In dimension at least two and the singular Wiener range, a normalized homogeneous structural
weak solution with values in [0, 1] almost everywhere has a continuous representative and a
spatial Hölder bound from the origin at time zero on the inner ball. -/
theorem _root_.PParabolic.Coefficient.Internal.homogeneous_singular_interior_holder
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (hb : p.val < 2) (ν Λ : ℝ) :
    ∃ (C α : ℝ), 0 < C ∧ 0 < α ∧
      ∀ (A : StructureOperator n) [IsPStructure p ν Λ A] (u : Space n × ℝ → ℝ),
        PParabolic.Coefficient.IsWeakSolution p A (euclideanBall (n := n) 2 ×ˢ Ioo (-2 : ℝ) 2) u →
        (∀ᵐ z ∂volume.restrict (euclideanBall (n := n) 2 ×ˢ Ioo (-2 : ℝ) 2), u z ∈ Icc 0 1) →
        ∃ v : Space n × ℝ → ℝ,
          ContinuousOn v (euclideanBall (n := n) 2 ×ˢ Ioo (-2 : ℝ) 2) ∧
          v =ᵐ[volume.restrict (euclideanBall (n := n) 2 ×ˢ Ioo (-2 : ℝ) 2)] u ∧
          ∀ x ∈ euclideanBall (n := n) 1, |v (x,0) - v (0,0)| ≤ C * spatialLength x ^ α := by
  apply holder_of_fixed_top p ν Λ
  intro hν hΛ
  have hn₁ : 1 ≤ n := by omega
  obtain ⟨η, δ, ε, hη, hδ, hε, hunit⟩ :=
    _root_.PParabolic.Coefficient.Internal.dr8_exists_singular_unit_positivity n hn p hb hν hΛ
  have hpos : Continuity.Internal.SingularPositivity n p ν Λ (1/2) :=
    ⟨η, δ, ε, hη, hδ, hε,
      _root_.PParabolic.Coefficient.Internal.dr8_unit_positivity_to_positivityEstimate hunit⟩
  let providers : Continuity.Internal.PositivityProviders n p ν Λ (1/2) := {
    degenerate := fun h => (not_lt_of_ge hb.le h).elim
    quadratic := fun h => (hb.ne h).elim
    singular := fun _ => hpos }
  obtain ⟨K₀, β, θ, hK₀, hβ, hθ, hcontract⟩ :=
    Continuity.Internal.exists_contraction_of_providers hn₁ providers
  obtain ⟨K, σ, χ, hK, _, hσ, _, hσ₈, hfit, _, _, hiter⟩ :=
    Continuity.Internal.exists_iteration_estimate_of_contraction hn₁ hK₀ hβ hθ hcontract
  exact ⟨β, θ, σ, χ, K, hθ, hK, hσ, hσ₈, hfit, hiter⟩

section ReceivingFit

open Equation.LocalEnergy.Scaling (affineSpaceTime)

set_option linter.unusedVariables false in
/-- At or above the singular cutoff, the trial condenser fits the prescribed one. -/
theorem _root_.PParabolic.Coefficient.Internal.singular_cylinder_fit
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (hs : p.val < 2) (w : IntrinsicConstants)
    (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ) (a : ℝ) (ha : 0 < a)
    (j : {j : ℕ // 0 < j}) (q : ℝ) (hq : 0 < q) (hqa : q ≤ a)
    (htrial : w.Cstar * q * (intrinsicRadius p j.val q hq) ^ n <
      parabolicCapacity hn p hp ν Λ ν₁ A
        (CapacityDatum.ofBall (intrinsicCapacityData p Θ hΘ w.L w.four_lt_L a ha j q hq hqa)))
    (hfit : intrinsicFittingCutoff p w j.val ≤ q) :
    let d := intrinsicCapacityData p Θ hΘ w.L w.four_lt_L a ha j q hq hqa;
    (intrinsicRadius p j.val q hq) ^ p.val ≤ (potentialScale p j.val) ^ p.val / (8 * w.L) ^ p.val ∧
      d.compactSet ⊆ (potentialTestData p Θ hΘ a ha j.val).compactSet ∧
      euclideanBall (n := n) d.radius ⊆ euclideanBall (potentialScale p j.val) := by
  dsimp only
  obtain ⟨_, hsets⟩ := potentialTestSets p Θ hΘ j
  have hgeometry := intrinsicTrialDatum_fits_of_cutoff_le p hs w Θ hΘ a ha j.val q hq hfit
  have hrad := intrinsicRadius_fits_of_cutoff_le p hs w j.val q hq hfit
  have hL : 0 < 8 * w.L := by linarith [w.four_lt_L]
  have hr := (Equation.Internal.Sufficiency.intrinsic_radius_identity p j.val q hq).2.1
  refine ⟨?_, ?_, hgeometry.1⟩
  · apply (le_div_iff₀ (Real.rpow_pos_of_pos hL _)).2
    rw [mul_comm, ← Real.mul_rpow hL.le hr.le]
    exact Real.rpow_le_rpow (mul_nonneg hL.le hr.le) hrad p.pos.le
  · rw [(hsets a ha).1]
    exact hgeometry.2

/-- Above the singular cutoff, successful fitted trials give the lower bound at their supremum. -/
theorem _root_.PParabolic.Coefficient.Internal.singular_lower_supremum
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (hs : p.val < 2) (w : IntrinsicConstants)
    (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (hrec : ReceptionAt p A w)
    (Θ : PerronDomain n) (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier)
    (a : ℝ) (ha : 0 < a) (j : {j : ℕ // 0 < j}) :
    (intrinsicFittingCutoff p w j.val <
      intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen w.L w.Cstar w.four_lt_L w.Cstar_pos a ha j →
      w.c₀ * (intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen w.L w.Cstar w.four_lt_L
        w.Cstar_pos a ha j) ≤ a * (potentialWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen a ha j)) ∧
    (intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen w.L w.Cstar w.four_lt_L w.Cstar_pos a ha j ≤
      intrinsicFittingCutoff p w j.val →
      0 ≤ a * (potentialWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen a ha j)) := by
  let d := Coefficient.CapacityDatum.ofBall (potentialTestData p Θ.carrier Θ.isOpen a ha j.val)
  have hnonneg : 0 ≤ a * potentialWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen a ha j := by
    rw [potentialWienerTerm, mul_div_cancel₀ _ ha.ne']
    exact (((compactPotential_characterization hn p hp ν Λ ν₁ A d _).mpr rfl) _).2.1
  refine ⟨?_, fun _ => hnonneg⟩
  let S : Set ℝ := {q | ∃ (hq : 0 < q) (hqa : q ≤ a),
    w.Cstar * q * (intrinsicRadius p j.val q hq) ^ n <
      parabolicCapacity hn p hp ν Λ ν₁ A (CapacityDatum.ofBall
        (intrinsicCapacityData p Θ.carrier Θ.isOpen w.L w.four_lt_L a ha j q hq hqa))} ∪ {0}
  change intrinsicFittingCutoff p w j.val < sSup S → w.c₀ * sSup S ≤ _
  intro hcut
  by_contra! hfail
  have hc := w.c₀_pos
  have hδ : 0 < intrinsicFittingCutoff p w j.val := by
    rw [singular_fitting_cutoff p hs w A hrec j]
    have hL : 0 < 8 * w.L := by linarith [w.four_lt_L]
    exact mul_pos (Real.rpow_pos_of_pos hL _) (Real.rpow_pos_of_pos (by norm_num) _)
  have hthreshold := (div_lt_iff₀ hc).2 (hfail.trans_le (mul_comm _ _).le)
  have hS : S.Nonempty := ⟨0, Or.inr rfl⟩
  obtain ⟨q, hq | hq, hqgt⟩ := exists_lt_of_lt_csSup hS (max_lt hcut hthreshold)
  · obtain ⟨hq, hqa, htrial⟩ := hq
    have hfit := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hqgt)
    obtain ⟨_, hK, hB⟩ := singular_cylinder_fit hn p hp ν Λ ν₁ hs w A
      Θ.carrier Θ.isOpen a ha j q hq hqa htrial hfit
    obtain ⟨_, hupper, _, hlower⟩ := prescribed_lower hn p hp ν Λ ν₁ w A hrec Θ hzero
      a ha j q hq hqa htrial hK (hB.trans fun x hx => by
        change spatialLength x < 2 * potentialScale p j.val
        exact (show spatialLength x < potentialScale p j.val from hx).trans
          (by linarith only [Boundary.Necessity.potentialScale_pos p j.val]))
    exact (not_lt_of_ge ((hlower hs).trans hupper))
      (((div_lt_iff₀ hc).1 (lt_of_le_of_lt (le_max_right _ _) hqgt)).trans_le
        (mul_comm _ _).le)
  · have hq0 : q = 0 := Set.mem_singleton_iff.mp hq
    exact (not_lt_of_ge hδ.le) (hq0 ▸ (le_max_left _ _).trans_lt hqgt)

set_option linter.unusedVariables false in
/-- Normalize the earlier potential on a fixed cylinder with room around the receiving slice. -/
theorem _root_.PParabolic.Coefficient.Internal.receiving_holder_scale_fit
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Θ : PerronDomain n) (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier)
    (a : ℝ) (ha : 0 < a) :
    ∃ (C β : ℝ), 0 < C ∧ 0 < β ∧ ∃ J : ℕ, ∀ (j : {j : ℕ // 0 < j}), J ≤ j.val →
      ∃ (r : ℝ) (hr : 0 < r) (old : Space n × ℝ → ℝ),
        let d := CapacityDatum.ofBall (potentialTestData p Θ.carrier Θ.isOpen a ha j.val);
        (∀ z : continuation d.domain d.bottom, old z.val = compactPotential hn p hp ν Λ ν₁ A
          (CapacityDatum.ofBall (potentialTestData p Θ.carrier Θ.isOpen a ha j.val)) z) ∧
        let s₀ := a ^ (2 - p.val) * r ^ p.val;
        let chart := Equation.LocalEnergy.Scaling.affineSpaceTime (0 : Space n) 0 r s₀;
        let Ah := rescaledOperator p A (0 : Space n × ℝ) r a hr ha;
        let uh := fun z => old (chart z) / a;
        MapsTo chart (closure (euclideanBall (n := n) 2 ×ˢ Ioo (-2 : ℝ) 2))
          (euclideanBall (n := n) (2 * (potentialScale p j.val)) ×ˢ
            Ioo (-(intrinsicTime j.val)) (intrinsicTime j.val)) ∧
        IsPStructure p ν Λ Ah ∧
        PParabolic.Coefficient.IsWeakSolution p Ah (euclideanBall (n := n) 2 ×ˢ Ioo (-2 : ℝ) 2) uh ∧
        (∀ z ∈ (euclideanBall (n := n) 2 ×ˢ Ioo (-2 : ℝ) 2), uh z ∈ Icc 0 1) ∧
        receivingRadius p j / r ≤ C * (2 : ℝ) ^ (-β * j.val) := by
  have hpval := p.pos
  let k := (a ^ (p.val - 2) / 4) ^ (1 / p.val)
  have hk : 0 < k := by dsimp [k]; positivity
  have hkpow : k ^ p.val = a ^ (p.val - 2) / 4 := by
    dsimp [k]
    rw [← Real.rpow_mul (by positivity), div_mul_cancel₀ _ p.pos.ne', Real.rpow_one]
  have hβ : 0 < 1 / p.val := by positivity
  have hs (j : ℕ) : 0 < intrinsicTime j := by unfold intrinsicTime; positivity
  have hR : Tendsto (potentialScale p) atTop (𝓝 0) := by
    have hexp : 0 < 1 / (2 * p.val) := by positivity
    have ht : Tendsto intrinsicTime atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    change Tendsto (fun j : ℕ => intrinsicTime j ^ (1 / (2 * p.val))) atTop (𝓝 0)
    simpa only [Function.comp_def, Real.zero_rpow hexp.ne'] using
      ((Real.continuous_rpow_const hexp.le).continuousAt (x := (0 : ℝ))).tendsto.comp ht
  have hkR : Tendsto (fun j => k * potentialScale p j) atTop (𝓝 0) := by
    simpa only [mul_zero] using hR.const_mul k
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (hkR.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨k⁻¹, 1 / p.val, inv_pos.mpr hk, hβ, J, ?_⟩
  intro j hj
  let R := potentialScale p j.val
  let s := intrinsicTime j.val
  let r := k * s ^ (1 / p.val)
  have hRp : 0 < R := Boundary.Necessity.potentialScale_pos p j.val
  have hr : 0 < r := mul_pos hk (Real.rpow_pos_of_pos (hs j.val) _)
  have hsmall : r < R := by
    have he : (1 / (2 * p.val)) * 2 = 1 / p.val := by ring
    have hsq : s ^ (1 / p.val) = R ^ 2 := by
      change s ^ (1 / p.val) = (s ^ (1 / (2 * p.val))) ^ (2 : ℕ)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hs j.val).le]
      norm_num only [Nat.cast_ofNat]
      rw [he]
    change k * s ^ (1 / p.val) < R
    rw [hsq, pow_two, ← mul_assoc]
    apply mul_lt_of_lt_one_left hRp
    exact hJ j.val hj
  have hclock : a ^ (2 - p.val) * r ^ p.val = s / 4 := by
    dsimp only [r]
    rw [Real.mul_rpow hk.le (Real.rpow_nonneg (hs j.val).le _), hkpow,
      ← Real.rpow_mul (hs j.val).le, div_mul_cancel₀ _ p.pos.ne', Real.rpow_one]
    rw [show a ^ (2 - p.val) * (a ^ (p.val - 2) / 4 * intrinsicTime j.val) =
      (a ^ (2 - p.val) * a ^ (p.val - 2)) * (s / 4) by change _ = _ * (intrinsicTime j.val / 4); ring,
      ← Real.rpow_add ha, show 2 - p.val + (p.val - 2) = 0 by ring, Real.rpow_zero, one_mul]
  obtain ⟨old, hOld, _, hPara, hBound⟩ :=
    source_free_slice_neighborhood hn p hp ν Λ ν₁ A Θ hzero a ha j
  refine ⟨r, hr, old, hOld, ?_⟩
  dsimp only
  let V := euclideanBall (n := n) 2 ×ˢ Ioo (-2 : ℝ) 2
  let U := euclideanBall (n := n) (2 * R) ×ˢ Ioo (-s) s
  let chart := affineSpaceTime (0 : Space n) 0 r (a ^ (2 - p.val) * r ^ p.val)
  have hV : IsOpen V := (Analysis.isOpen_euclideanBall _).prod isOpen_Ioo
  have hmaps : MapsTo chart (closure V) U := by
    intro z hz
    obtain ⟨hx, ht⟩ : spatialLength z.1 ≤ 2 ∧ z.2 ∈ Icc (-2 : ℝ) 2 := by
      apply closure_minimal ?_ ((isClosed_le (Analysis.continuous_spatialLength.comp continuous_fst)
          continuous_const).inter (isClosed_Icc.preimage continuous_snd)) hz
      exact fun _ hy => ⟨(show spatialLength _ < _ from hy.1).le, ⟨hy.2.1.le, hy.2.2.le⟩⟩
    refine ⟨?_, ?_⟩
    · change spatialLength (0 + r • z.1) < 2 * R
      rw [zero_add, Analysis.spatialLength_smul, abs_of_pos hr]
      exact (mul_le_mul_of_nonneg_left hx hr.le).trans_lt (by linarith)
    · change 0 + (a ^ (2 - p.val) * r ^ p.val) * z.2 ∈ Ioo (-s) s
      rw [zero_add, hclock]
      have hsp : 0 < s := hs j.val
      constructor <;> nlinarith [ht.1, ht.2]
  have hMapV : MapsTo chart V U := hmaps.mono_left subset_closure
  obtain ⟨G, hG⟩ := hPara.2
  obtain ⟨hA, hscaled⟩ := Continuity.isWeakSolutionWith_rescaled (ν := ν) (Λ := Λ) hG
    (0 : Space n × ℝ) hr ha
  refine ⟨hmaps, hA, ?_, ?_, ?_⟩
  · have hval : Equation.Internal.LocalEnergy.Scaling.scaledValue (0 : Space n) 0 r
        (a ^ (2 - p.val) * r ^ p.val) a old = (fun z => old (chart z) / a) := by
      funext z
      change a⁻¹ * old (chart z) = old (chart z) / a
      rw [div_eq_inv_mul]
    change PParabolic.Coefficient.IsWeakSolution p _ V (fun z => old (chart z) / a)
    rw [← hval]
    exact ⟨_, hscaled.restrict hV hMapV⟩
  · intro z hz
    have hz' := hBound _ (hMapV hz)
    exact ⟨div_nonneg hz'.1 ha.le, (div_le_one ha).2 hz'.2⟩
  · apply le_of_eq
    have hpow : s ^ (1 / p.val) = (2 : ℝ) ^ (-(1 / p.val) * j.val) := by
      change ((2 : ℝ)⁻¹ ^ j.val) ^ (1 / p.val) = _
      rw [← Real.rpow_natCast (2 : ℝ)⁻¹ j.val, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2⁻¹),
        Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring
    change s ^ (2 / p.val) / (k * s ^ (1 / p.val)) = _
    rw [div_mul_eq_div_div_swap, ← Real.rpow_sub (hs j.val),
      show 2 / p.val - 1 / p.val = 1 / p.val by ring, hpow]
    ring

end ReceivingFit

section SliceRieszAtom

open FunctionSpaces (spatialMeasure)
open scoped ENNReal

/-- A nonnegative unit-mass kernel sees the one-sided trace as its support shrinks. -/
private theorem tendsto_slice_trace_kernel {I : Set ℝ} {F : ℝ → ℝ} {L δ : ℝ}
    (hF : IntegrableOn F (Ioo (-δ) δ)) (hL : Tendsto F (𝓝[I] 0) (𝓝 L))
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0)) (w : ℕ → ℝ → ℝ)
    (hw : ∀ k, Continuous (w k)) (hw₀ : ∀ k t, 0 ≤ w k t)
    (hwSupp : ∀ k, ∀ᵐ t ∂volume.restrict (Ioo (-δ) δ), w k t ≠ 0 → t ∈ I ∧ |t| ≤ ε k)
    (hwMass : ∀ k, (∫ t in Ioo (-δ) δ, w k t) = 1) :
    Tendsto (fun k => ∫ t in Ioo (-δ) δ, w k t * F t) atTop (𝓝 L) := by
  apply Metric.tendsto_nhds.2
  intro η hη
  have hNear := hL.eventually (Metric.ball_mem_nhds L (half_pos hη))
  rw [eventually_nhdsWithin_iff] at hNear
  obtain ⟨ρ, hρ, hρF⟩ := Metric.eventually_nhds_iff.mp hNear
  filter_upwards [hε.eventually (gt_mem_nhds hρ)] with k hk
  let J := Ioo (-δ) δ
  have hwInt : Integrable (w k) (volume.restrict J) := ((hw k).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hFi : Integrable (fun t => w k t * F t) (volume.restrict J) := by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := -δ) (b := δ)).bddAbove_image (hw k).norm.continuousOn
    apply (hF.norm.const_mul M).mono'
    · exact (hw k).aestronglyMeasurable.mul hF.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet J)] with t ht
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hM (mem_image_of_mem _ (Ioo_subset_Icc_self ht))) (norm_nonneg _)
  have heq : (∫ t in J, w k t * F t) - L = ∫ t in J, w k t * F t - w k t * L := by
    rw [integral_sub hFi (hwInt.mul_const L), integral_mul_const, hwMass k, one_mul]
  change dist (∫ t in J, w k t * F t) L < η
  rw [Real.dist_eq, heq]
  calc
    |∫ t in J, w k t * F t - w k t * L| ≤ ∫ t in J, ‖w k t * F t - w k t * L‖ :=
      Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
    _ ≤ ∫ t in J, w k t * (η / 2) := by
      apply integral_mono_ae (hFi.sub (hwInt.mul_const L)).norm (hwInt.mul_const _)
      filter_upwards [hwSupp k] with t ht
      change ‖w k t * F t - w k t * L‖ ≤ _
      rw [← mul_sub, norm_mul, Real.norm_eq_abs (w k t), abs_of_nonneg (hw₀ k t)]
      by_cases hwz : w k t = 0
      · simp [hwz]
      · obtain ⟨htI, htε⟩ := ht hwz
        apply mul_le_mul_of_nonneg_left _ (hw₀ k t)
        have htρ : dist t 0 < ρ := by simpa [Real.dist_eq] using htε.trans_lt hk
        have hdist := hρF htρ htI
        exact le_of_lt (by simpa only [Metric.mem_ball, Real.dist_eq, Real.norm_eq_abs] using hdist)
    _ < η := by rw [integral_mul_const, hwMass k, one_mul]; linarith

private theorem slice_transition_deriv_zero {m : ℝ → ℝ} (hm : Continuous m)
    {t : ℝ} (ht : m t < 0 ∨ 1 < m t) :
    deriv (fun s => Real.smoothTransition (m s)) t = 0 := by
  rcases ht with ht | ht
  · have he : (fun s => Real.smoothTransition (m s)) =ᶠ[𝓝 t] fun _ => 0 :=
      ((hm.continuousAt.eventually (gt_mem_nhds ht))).mono
        (fun _ hs => Real.smoothTransition.zero_of_nonpos hs.le)
    rw [he.deriv_eq, deriv_const]
  · have he : (fun s => Real.smoothTransition (m s)) =ᶠ[𝓝 t] fun _ => 1 :=
      ((hm.continuousAt.eventually (lt_mem_nhds ht))).mono
        (fun _ hs => Real.smoothTransition.one_of_one_le hs.le)
    rw [he.deriv_eq, deriv_const]

private theorem slice_transition_average {F : ℝ → ℝ} {L δ : ℝ}
    (hF : IntegrableOn F (Ioo (-δ) δ)) (ε : ℕ → ℝ)
    (hε : ∀ k, 0 < ε k ∧ ε k < δ) (hε₀ : Tendsto ε atTop (𝓝 0))
    (b : Bool) (hL : Tendsto F (𝓝[if b then Iio 0 else Ioi 0] 0) (𝓝 L)) :
    Tendsto (fun k => ∫ t in Ioo (-δ) δ,
      deriv (fun y => Real.smoothTransition ((if b then 1 else 0) + y / ε k)) t * F t)
      atTop (𝓝 L) := by
  let f (k : ℕ) (t : ℝ) := Real.smoothTransition ((if b then 1 else 0) + t / ε k)
  have hfd (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (f k) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.add (contDiff_id.div_const _))
  have hfc (k : ℕ) : Continuous (deriv (f k)) := (hfd k).continuous_deriv (by simp)
  have hn (k : ℕ) (t : ℝ) : 0 ≤ deriv (f k) t := by
    apply Monotone.deriv_nonneg
    exact Real.smoothTransition.monotone.comp (fun x y h =>
      add_le_add_right (div_le_div_of_nonneg_right h (hε k).1.le) _)
  have hδ k := (hε k).2
  have hp k := (hε k).1
  have hmass (k : ℕ) : (∫ t in Ioo (-δ) δ, deriv (f k) t) = 1 := by
    have hend₁ : f k (-δ) = 0 := by
      apply Real.smoothTransition.zero_of_nonpos
      have hh := (div_lt_iff₀ (hp k)).2 (show -δ < -1 * ε k by linarith [hδ k])
      cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;> linarith
    have hend₂ : f k δ = 1 := by
      apply Real.smoothTransition.one_of_one_le
      have hh := (lt_div_iff₀ (hp k)).2 (show 1 * ε k < δ by linarith [hδ k])
      cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;> linarith
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [hp k, hδ k]),
      intervalIntegral.integral_deriv_eq_sub (fun t _ => ((hfd k).differentiable (by simp)).differentiableAt)
        ((hfc k).intervalIntegrable _ _), hend₁, hend₂, sub_zero]
  have hsupp (k : ℕ) : ∀ᵐ t ∂volume.restrict (Ioo (-δ) δ),
      deriv (f k) t ≠ 0 → t ∈ (if b then Iio 0 else Ioi 0) ∧ |t| ≤ ε k := by
    have hne (x : ℝ) : ∀ᵐ t ∂volume.restrict (Ioo (-δ) δ), t ≠ x :=
      ae_mono Measure.restrict_le_self ((ae_iff.mpr (by simp)))
    filter_upwards [hne 0] with t ht hz
    have hrange : ¬ ((if b then 1 else 0) + t / ε k < 0 ∨
        1 < (if b then 1 else 0) + t / ε k) := fun h =>
      hz (slice_transition_deriv_zero (continuous_const.add (continuous_id.div_const _)) h)
    push Not at hrange
    have hneg : -ε k ≤ t := by
      have hh : -1 ≤ t / ε k := by
        cases b <;> simp at hrange <;> linarith [hrange.1]
      simpa using (le_div_iff₀ (hp k)).mp hh
    have hpos : t ≤ ε k := by
      have hh : t / ε k ≤ 1 := by
        cases b <;> simp at hrange <;> linarith [hrange.2]
      simpa using (div_le_iff₀ (hp k)).mp hh
    refine ⟨?_, abs_le.mpr ⟨hneg, hpos⟩⟩
    cases b
    · change 0 < t
      have hh : 0 ≤ t / ε k := by simpa using hrange.1
      exact lt_of_le_of_ne (by simpa using (le_div_iff₀ (hp k)).mp hh) (Ne.symm ht)
    · change t < 0
      have hh : t / ε k ≤ 0 := by simpa using hrange.2
      exact lt_of_le_of_ne (by simpa using (div_le_iff₀ (hp k)).mp hh) ht
  exact tendsto_slice_trace_kernel hF hL ε hε₀ (fun k => deriv (f k)) hfc hn hsupp hmass

open Equation.Internal.LocalEnergy.Weak
  (tensorTest contDiff_tensorTest hasCompactSupport_tensorTest tsupport_tensorTest_subset
    testSpatialGradient_tensorTest testTimeDerivative_tensorTest)

private theorem slice_riesz_pairing {n : ℕ} {p : Exponent} {A : StructureOperator n}
    (d : CapacityDatum n) {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    {μ : Measure (continuation d.domain d.bottom)}
    (hμ : IsRieszMeasureWith p A (continuation d.domain d.bottom) u G μ) (h0 : d.bottom < 0)
    (φ : Space n → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ d.domain.carrier) (L R : ℝ)
    (hl : Tendsto (fun t : ℝ => ∫ x in d.domain.carrier, u (x,t) * φ x) (𝓝[<] 0) (𝓝 L))
    (hr : Tendsto (fun t : ℝ => ∫ x in d.domain.carrier, u (x,t) * φ x) (𝓝[>] 0) (𝓝 R)) :
    (∫ z, φ z.val.1 ∂μ.restrict {z | z.val.2 = 0}) = R - L := by
  let D := d.domain.carrier
  let U := continuation d.domain d.bottom
  let δ := -d.bottom / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let J := Ioo (-δ) δ
  have hJU : Icc (-δ) δ ⊆ Ioi d.bottom := fun t ht => by
    have hh := ht.1
    change -δ ≤ t at hh
    dsimp [δ] at hh
    change d.bottom < t
    linarith
  obtain ⟨χ, hχ, hcχ, hsχ, _, hχone⟩ :=
    Analysis.Internal.exists_smooth_compact_cutoff (isCompact_Icc (a := -δ) (b := δ))
      isOpen_Ioi hJU
  have hχone' {t : ℝ} (ht : t ∈ Icc (-δ) δ) : χ =ᶠ[𝓝 t] fun _ => 1 :=
    hχone.filter_mono (nhds_le_nhdsSet ht)
  let mkTest (θ : ℝ → ℝ) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
      (hcθ : HasCompactSupport θ) (hsθ : tsupport θ ⊆ Ioi d.bottom) :
      Analysis.smoothTestSubmodule U :=
    ⟨tensorTest φ θ, contDiff_tensorTest hφ hθ, hasCompactSupport_tensorTest hcφ hcθ,
      (tsupport_tensorTest_subset φ θ).trans (Set.prod_mono hsφ hsθ)⟩
  let f : Space n × ℝ → ℝ := fun z => u z * φ z.1
  let g : Space n × ℝ → ℝ := fun z => inner ℝ (A z (G z)) (FunctionSpaces.smoothSpatialGradient φ z.1)
  have hres (θ : ℝ → ℝ) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hcθ : HasCompactSupport θ)
      (hsθ : tsupport θ ⊆ Ioi d.bottom) (z : Space n × ℝ) :
      weakIntegrand A u G (mkTest θ hθ hcθ hsθ).val z =
        θ z.2 * g z - deriv θ z.2 * f z := by
    simp only [weakIntegrand, mkTest, testTimeDerivative_tensorTest (hφ.of_le (by simp))
      (hθ.of_le (by simp)), testSpatialGradient_tensorTest (hφ.of_le (by simp)) (hθ.of_le (by simp)),
      inner_smul_right, f, g]
    ring
  let μJ : Measure (Space n × ℝ) := volume.restrict (D ×ˢ J)
  have hsub : D ×ˢ J ⊆ U := Set.prod_mono Subset.rfl (Ioo_subset_Icc_self.trans hJU)
  have hjm : MeasurableSet (D ×ˢ J) := d.domain.isOpen.measurableSet.prod measurableSet_Ioo
  have hgi : Integrable g μJ := by
    have hi := (hμ.1.integrableTests (mkTest χ hχ hcχ hsχ)).mono_measure
      (μ := μJ) (Measure.restrict_mono hsub le_rfl)
    apply hi.congr
    filter_upwards [ae_restrict_mem hjm] with z hz
    have he := hχone' (Ioo_subset_Icc_self hz.2)
    rw [hres χ hχ hcχ hsχ, he.self_of_nhds, he.deriv_eq, deriv_const, zero_mul, sub_zero, one_mul]
  let ξ (t : ℝ) := t * χ t
  have hξ : ContDiff ℝ (⊤ : ℕ∞) ξ := contDiff_id.mul hχ
  have hcξ : HasCompactSupport ξ := hcχ.mul_left
  have hsξ : tsupport ξ ⊆ Ioi d.bottom := tsupport_mul_subset_right.trans hsχ
  have hfi : Integrable f μJ := by
    have hi := (hμ.1.integrableTests (mkTest ξ hξ hcξ hsξ)).mono_measure
      (μ := μJ) (Measure.restrict_mono hsub le_rfl)
    have htg : Integrable (fun z => z.2 * g z) μJ := by
      apply (hgi.norm.const_mul δ).mono'
      · exact continuous_snd.aestronglyMeasurable.mul hgi.aestronglyMeasurable
      filter_upwards [ae_restrict_mem hjm] with z hz
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨hz.2.1.le, hz.2.2.le⟩) (norm_nonneg _)
    apply (htg.sub hi).congr
    filter_upwards [ae_restrict_mem hjm] with z hz
    have he : ξ =ᶠ[𝓝 z.2] id :=
      (hχone' (Ioo_subset_Icc_self hz.2)).mono (fun t ht => by simp [ξ, ht])
    change z.2 * g z - weakIntegrand A u G (mkTest ξ hξ hcξ hsξ).val z = _
    rw [hres ξ hξ hcξ hsξ, he.self_of_nhds, he.deriv_eq, deriv_id, id_eq, one_mul, sub_sub_cancel]
  let F (t : ℝ) := ∫ x in D, f (x,t)
  let P (t : ℝ) := ∫ x in D, g (x,t)
  have hprod : μJ = (volume.restrict D).prod (volume.restrict J) := by
    rw [Measure.prod_restrict]
    rfl
  have hFi : IntegrableOn F J := by rw [hprod] at hfi; exact hfi.integral_prod_right
  have hPi : IntegrableOn P J := by rw [hprod] at hgi; exact hgi.integral_prod_right
  let ε (k : ℕ) := (δ / 2) * (1 / ((k : ℝ) + 1))
  have hε (k : ℕ) : 0 < ε k ∧ ε k < δ := by
    have hk : (1 / ((k : ℝ) + 1)) ≤ 1 := (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) k])
    exact ⟨by dsimp [ε]; positivity,
      (mul_le_of_le_one_right (by positivity : 0 ≤ δ / 2) hk).trans_lt (by linarith)⟩
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε, mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (δ / 2)
  let left (k : ℕ) (t : ℝ) := Real.smoothTransition (1 + t / ε k)
  let right (k : ℕ) (t : ℝ) := Real.smoothTransition (0 + t / ε k)
  let θ (k : ℕ) (t : ℝ) := left k t - right k t
  have hlc (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (left k) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.add (contDiff_id.div_const _))
  have hrc (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (right k) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.add (contDiff_id.div_const _))
  have hθ (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (θ k) := (hlc k).sub (hrc k)
  have hθzero (k : ℕ) (t : ℝ) (ht : ε k ≤ |t|) : θ k t = 0 := by
    rcases le_or_gt 0 t with hh | hh
    · have hrt : 1 ≤ t / ε k := (le_div_iff₀ (hε k).1).2 (by simpa [abs_of_nonneg hh] using ht)
      simp [θ, left, right, Real.smoothTransition.one_of_one_le hrt,
        Real.smoothTransition.one_of_one_le (show 1 ≤ 1 + t / ε k by linarith)]
    · have hlt : t / ε k ≤ -1 := (div_le_iff₀ (hε k).1).2 (by
        rw [abs_of_neg hh] at ht
        linarith)
      simp [θ, left, right, Real.smoothTransition.zero_of_nonpos (show t / ε k ≤ 0 by linarith),
        Real.smoothTransition.zero_of_nonpos (show 1 + t / ε k ≤ 0 by linarith)]
  have hsθ (k : ℕ) : tsupport (θ k) ⊆ Icc (-(ε k)) (ε k) := by
    apply closure_minimal _ isClosed_Icc
    intro t ht
    exact abs_le.mp (le_of_not_gt (fun h => ht (hθzero k t h.le)))
  have hsθJ (k : ℕ) : tsupport (θ k) ⊆ J :=
    (hsθ k).trans (Icc_subset_Ioo (by linarith [(hε k).2]) (hε k).2)
  have hcθ (k : ℕ) : HasCompactSupport (θ k) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hsθ k)
  have habs (k : ℕ) (t : ℝ) : |θ k t| ≤ 1 := by
    apply abs_le.mpr
    dsimp [θ, left, right]
    constructor <;> linarith [Real.smoothTransition.nonneg (1 + t / ε k),
      Real.smoothTransition.le_one (1 + t / ε k), Real.smoothTransition.nonneg (0 + t / ε k),
      Real.smoothTransition.le_one (0 + t / ε k)]
  let test (k : ℕ) := mkTest (θ k) (hθ k) (hcθ k) ((hsθJ k).trans (Ioo_subset_Icc_self.trans hJU))
  have heq (k : ℕ) : (∫ z : U, φ z.val.1 * θ k z.val.2 ∂μ) =
      (∫ t in J, θ k t * P t) - (∫ t in J, deriv (θ k) t * F t) := by
    change (∫ z : U, (test k).val z.val ∂μ) = _
    rw [← hμ.2.2.2 (test k)]
    have hcomp : (∫ z in U, weakIntegrand A u G (test k).val z) =
        ∫ z in D ×ˢ J, weakIntegrand A u G (test k).val z := by
      have hout (W : Set (Space n × ℝ)) (hW : D ×ˢ J ⊆ W) :
          (∫ z in W, weakIntegrand A u G (test k).val z) =
            ∫ z, weakIntegrand A u G (test k).val z := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro z hz
        apply weakIntegrand_eq_zero_of_notMem_tsupport
        intro hh
        have hK := tsupport_tensorTest_subset φ (θ k) hh
        exact hz (hW ⟨hsφ hK.1, hsθJ k hK.2⟩)
      exact (hout U hsub).trans (hout _ Subset.rfl).symm
    rw [hcomp]
    have hgi' : Integrable (fun z => θ k z.2 * g z) μJ := by
      apply hgi.norm.mono'
      · exact ((hθ k).continuous.comp continuous_snd).aestronglyMeasurable.mul hgi.aestronglyMeasurable
      exact ae_of_all _ fun z => by
        rw [norm_mul, Real.norm_eq_abs]
        simpa using mul_le_mul_of_nonneg_right (habs k z.2) (norm_nonneg (g z))
    have hresInt := (hμ.1.integrableTests (test k)).mono_measure
      (μ := μJ) (Measure.restrict_mono hsub le_rfl)
    have htest (z : Space n × ℝ) : weakIntegrand A u G (test k).val z =
        θ k z.2 * g z - deriv (θ k) z.2 * f z :=
      hres (θ k) (hθ k) (hcθ k) ((hsθJ k).trans (Ioo_subset_Icc_self.trans hJU)) z
    have hfi' : Integrable (fun z => deriv (θ k) z.2 * f z) μJ := by
      apply (hgi'.sub hresInt).congr
      exact ae_of_all _ fun z => by
        change θ k z.2 * g z - weakIntegrand A u G (test k).val z = _
        rw [htest, sub_sub_cancel]
    simp only [htest]
    change (∫ z, θ k z.2 * g z - deriv (θ k) z.2 * f z ∂μJ) = _
    rw [integral_sub hgi' hfi']
    rw [hprod] at hgi' hfi' ⊢
    rw [integral_prod_symm _ hgi', integral_prod_symm _ hfi']
    simp only [F, P, ← integral_const_mul]
  have hlimitθ (t : ℝ) (ht : t ≠ 0) : ∀ᶠ k in atTop, θ k t = 0 :=
    (hεlim.eventually (gt_mem_nhds (abs_pos.mpr ht))).mono (fun k hk => hθzero k t hk.le)
  have hflux : Tendsto (fun k => ∫ t in J, θ k t * P t) atTop (𝓝 0) := by
    rw [← integral_zero (α := ℝ) (G := ℝ) (μ := volume.restrict J)]
    apply tendsto_integral_of_dominated_convergence (fun t => ‖P t‖)
    · exact fun k => (hθ k).continuous.aestronglyMeasurable.mul hPi.aestronglyMeasurable
    · exact hPi.norm
    · exact fun k => ae_of_all _ fun t => by
        rw [norm_mul, Real.norm_eq_abs]
        simpa using mul_le_mul_of_nonneg_right (habs k t) (norm_nonneg (P t))
    · have hne : ∀ᵐ t ∂volume.restrict J, t ≠ (0 : ℝ) :=
        ae_mono Measure.restrict_le_self (ae_iff.mpr (by simp))
      filter_upwards [hne] with t ht
      apply tendsto_const_nhds.congr'
      exact (hlimitθ t ht).mono (fun k hk => by simp [hk])
  have htime : Tendsto (fun k => ∫ t in J, deriv (θ k) t * F t) atTop (𝓝 (L - R)) := by
    have hleft := slice_transition_average hFi ε hε hεlim true hl
    have hright := slice_transition_average hFi ε hε hεlim false hr
    apply (hleft.sub hright).congr'
    exact Eventually.of_forall fun k => by
      have hb (v : ℝ → ℝ) (hv : Continuous v) : Integrable (fun t => v t * F t) (volume.restrict J) := by
        obtain ⟨M, hM⟩ := (isCompact_Icc (a := -δ) (b := δ)).bddAbove_image hv.norm.continuousOn
        apply (hFi.norm.const_mul M).mono' (hv.aestronglyMeasurable.mul hFi.aestronglyMeasurable)
        filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet J)] with t ht
        change ‖v t * F t‖ ≤ _
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hM (mem_image_of_mem _ (Ioo_subset_Icc_self ht))) (norm_nonneg _)
      change (∫ t in J, deriv (left k) t * F t) - (∫ t in J, deriv (right k) t * F t) = _
      rw [← integral_sub (hb _ ((hlc k).continuous_deriv (by simp)))
        (hb _ ((hrc k).continuous_deriv (by simp)))]
      apply integral_congr_ae
      exact ae_of_all _ fun t => by
        change _ = deriv (left k - right k) t * _
        rw [deriv_sub ((hlc k).differentiable (by simp)).differentiableAt
          ((hrc k).differentiable (by simp)).differentiableAt]
        exact (sub_mul _ _ _).symm
  have hlim := (hflux.sub htime).congr' (Eventually.of_forall fun k => (heq k).symm)
  let S : Set U := {z | z.val.2 = 0}
  have hS : MeasurableSet S := (isClosed_eq (continuous_snd.comp continuous_subtype_val)
    continuous_const).measurableSet
  let : IsLocallyFiniteMeasure μ := hμ.2.1
  have hdom := Analysis.Internal.PotentialTheory.SmoothFunctionalMeasure.integrable_restrictSmoothTest μ
    (mkTest χ hχ hcχ hsχ)
  have hlim' : Tendsto (fun k => ∫ z : U, φ z.val.1 * θ k z.val.2 ∂μ)
      atTop (𝓝 (∫ z, φ z.val.1 ∂μ.restrict S)) := by
    rw [← integral_indicator hS]
    apply tendsto_integral_of_dominated_convergence (fun z : U => ‖(mkTest χ hχ hcχ hsχ).val z.val‖)
    · exact fun k => (contDiff_tensorTest hφ (hθ k)).continuous.comp continuous_subtype_val
          |>.aestronglyMeasurable
    · exact hdom.norm
    · intro k
      apply ae_of_all
      intro z
      by_cases hz : z.val.2 ∈ J
      · change ‖φ z.val.1 * θ k z.val.2‖ ≤ ‖φ z.val.1 * χ z.val.2‖
        rw [(hχone' (Ioo_subset_Icc_self hz)).self_of_nhds, mul_one, norm_mul, Real.norm_eq_abs (θ k _)]
        exact mul_le_of_le_one_right (norm_nonneg _) (habs k _)
      · rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hsθJ k h)), mul_zero, norm_zero]
        exact norm_nonneg _
    · apply ae_of_all
      intro z
      by_cases hz : z ∈ S
      · have ht : z.val.2 = 0 := hz
        simp [Set.indicator_of_mem hz, ht, θ, left, right]
      · rw [Set.indicator_of_notMem hz]
        exact tendsto_const_nhds.congr' ((hlimitθ _ hz).mono (fun k hk => by simp [hk]))
  simpa only [zero_sub, neg_sub] using tendsto_nhds_unique hlim' hlim

/-- A spatial density on the time-zero slice defines a locally finite measure
on the continuation. Pushforward recovers the ambient slice measure. -/
private theorem slice_density_measure {n : ℕ} (d : CapacityDatum n) (h0 : d.bottom < 0)
    (g : Space n → ℝ) (hg : LocallyIntegrableOn g d.domain.carrier volume) :
    let U := continuation d.domain d.bottom
    let m := Measure.comap (Subtype.val : U → Space n × ℝ) (sliceAtom d.domain.carrier g)
    IsLocallyFiniteMeasure m ∧ Measure.map Subtype.val m = sliceAtom d.domain.carrier g ∧
      ∀ φ : Analysis.smoothTestSubmodule U,
        (∫ z, φ.val z.val ∂m) =
          ∫ x in d.domain.carrier, (max (g x) 0) * φ.val (x, 0) := by
  intro U m
  let D := d.domain.carrier
  let i : Space n → Space n × ℝ := fun x => (x, 0)
  have hi : Continuous i := continuous_id.prodMk continuous_const
  have hU : IsOpen U := d.domain.isOpen.prod isOpen_Ioi
  let : LocallyCompactSpace U := hU.locallyCompactSpace
  let ρ := (volume.restrict D).withDensity (fun x => ENNReal.ofReal (g x))
  have hm : sliceAtom D g = Measure.map i ρ := rfl
  have hs : (sliceAtom D g).restrict U = sliceAtom D g := by
    rw [hm, Measure.restrict_map hi.measurable hU.measurableSet]
    have he : i ⁻¹' U = D := by ext x; exact ⟨fun h => h.1, fun h => ⟨h, h0⟩⟩
    rw [he]
    congr 1
    apply Measure.restrict_eq_self_of_ae_mem
    exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem d.domain.isOpen.measurableSet)
  have hpush : Measure.map Subtype.val m = sliceAtom D g := by
    dsimp only [m]
    rw [map_comap_subtype_coe hU.measurableSet, hs]
  have hfin : IsFiniteMeasureOnCompacts m := by
    constructor
    intro K hK
    let H : Set (Space n) := i ⁻¹' (Subtype.val '' K)
    have hH : IsCompact H := by
      have he : H = Prod.fst '' (Subtype.val '' K ∩ Prod.snd ⁻¹' ({0} : Set ℝ)) := by
        ext x
        constructor
        · intro hx
          exact ⟨i x, ⟨hx, rfl⟩, rfl⟩
        · rintro ⟨z, ⟨hz, ht⟩, rfl⟩
          change z.2 = 0 at ht
          change i z.1 ∈ Subtype.val '' K
          simpa only [i, ← ht, Prod.mk.eta] using hz
      rw [he]
      exact ((hK.image continuous_subtype_val).inter_right
        (isClosed_singleton.preimage continuous_snd)).image continuous_fst
    have hHD : H ⊆ D := fun x h => by
      obtain ⟨z, _, hz⟩ := h
      have hh := congrArg Prod.fst hz
      change z.val.1 = x at hh
      rw [← hh]
      exact z.property.1
    rw [show m K = (Measure.map Subtype.val m) (Subtype.val '' K) by
      rw [(MeasurableEmbedding.subtype_coe hU.measurableSet).map_apply, preimage_image_eq _ Subtype.val_injective],
      hpush, hm, Measure.map_apply hi.measurable (hK.image continuous_subtype_val).measurableSet]
    change ρ H < ∞
    rw [withDensity_apply _ hH.measurableSet, Measure.restrict_restrict_of_subset hHD]
    have hInt := hg.integrableOn_compact_subset hHD hH
    apply lt_of_le_of_lt (lintegral_mono fun x => ?_) hInt.hasFiniteIntegral
    exact Real.ofReal_le_enorm _
  let : IsFiniteMeasureOnCompacts m := hfin
  refine ⟨inferInstance, hpush, ?_⟩
  intro φ
  rw [← (MeasurableEmbedding.subtype_coe hU.measurableSet).integral_map,
    hpush, hm, integral_map hi.measurable.aemeasurable φ.property.1.continuous.aestronglyMeasurable]
  unfold ρ
  rw [integral_withDensity_eq_integral_toReal_smul₀ (f := fun x => ENNReal.ofReal (g x))
      (ENNReal.measurable_ofReal.comp_aemeasurable hg.aestronglyMeasurable.aemeasurable)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [i, ENNReal.toReal_ofReal', smul_eq_mul]

set_option linter.unusedVariables false in
/-- The nonnegative Riesz atom at time zero is the jump of the spatial traces. -/
theorem _root_.PParabolic.Coefficient.Internal.slice_riesz_atom
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (d : CapacityDatum n) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (μ : Measure (continuation d.domain d.bottom))
    (hμ : IsRieszMeasureWith p A (continuation d.domain d.bottom) u G μ) (h0 : d.bottom < 0)
    (l r : Space n → ℝ)
    (hloc₁ : LocallyIntegrableOn l d.domain.carrier volume)
    (hloc₂ : LocallyIntegrableOn r d.domain.carrier volume)
    (hl : ∀ φ : Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ d.domain.carrier →
      Tendsto (fun t : ℝ => ∫ x in d.domain.carrier, u (x,t) * φ x) (𝓝[<] (0 : ℝ))
        (𝓝 (∫ x in d.domain.carrier, l x * φ x)))
    (hr : ∀ φ : Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ d.domain.carrier →
      Tendsto (fun t : ℝ => ∫ x in d.domain.carrier, u (x,t) * φ x) (𝓝[>] (0 : ℝ))
        (𝓝 (∫ x in d.domain.carrier, r x * φ x))) :
    (∀ᵐ x ∂spatialMeasure d.domain.carrier, 0 ≤ r x - l x) ∧
      (Measure.map Subtype.val μ).restrict (Prod.snd ⁻¹' ({0} : Set ℝ)) =
        sliceAtom d.domain.carrier (r - l) := by
  classical
  let U := continuation d.domain d.bottom
  let D := d.domain.carrier
  let S : Set U := {z | z.val.2 = 0}
  let T : Set (Space n × ℝ) := Prod.snd ⁻¹' ({0} : Set ℝ)
  let m := μ.restrict S
  let raw := r - l
  have hU : IsOpen U := d.domain.isOpen.prod isOpen_Ioi
  have hD : MeasurableSet D := d.domain.isOpen.measurableSet
  have hT : MeasurableSet T := measurable_snd (measurableSet_singleton _)
  have hraw : LocallyIntegrableOn raw D volume := hloc₂.sub hloc₁
  let g := hraw.aestronglyMeasurable.mk raw
  have hgMeas : Measurable g := hraw.aestronglyMeasurable.measurable_mk
  have hgEq : raw =ᵐ[volume.restrict D] g := hraw.aestronglyMeasurable.ae_eq_mk
  have hg : LocallyIntegrableOn g D volume := by
    apply (locallyIntegrableOn_iff d.domain.isOpen.isLocallyClosed).mpr
    intro H hHD hH
    exact (hraw.integrableOn_compact_subset hHD hH).congr
      (hgEq.filter_mono (ae_mono (Measure.restrict_mono hHD le_rfl)))
  let mp := Measure.comap (Subtype.val : U → Space n × ℝ) (sliceAtom D g)
  let mn := Measure.comap (Subtype.val : U → Space n × ℝ) (sliceAtom D (-g))
  obtain ⟨hpLoc, hpPush, hpTest⟩ := slice_density_measure d h0 g hg
  obtain ⟨hnLoc, hnPush, hnTest⟩ := slice_density_measure d h0 (-g) hg.neg
  let : LocallyCompactSpace U := hU.locallyCompactSpace
  let : IsLocallyFiniteMeasure μ := hμ.2.1
  let : IsLocallyFiniteMeasure mp := hpLoc
  let : IsLocallyFiniteMeasure mn := hnLoc
  let : IsLocallyFiniteMeasure m := inferInstanceAs (IsLocallyFiniteMeasure (μ.restrict S))
  let : IsFiniteMeasureOnCompacts (m + mn) := ⟨fun K hK => by
    rw [Measure.add_apply]
    exact ENNReal.add_lt_top.mpr ⟨hK.measure_lt_top, hK.measure_lt_top⟩⟩
  let : IsLocallyFiniteMeasure (m + mn) := inferInstance
  have hmeq : m + mn = mp := by
    apply measure_eq_of_integral_smoothTest_eq hU
    intro φ
    let ψ (x : Space n) := φ.val (x, 0)
    have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := φ.property.1.comp (contDiff_id.prodMk contDiff_const)
    let K := Prod.fst '' tsupport φ.val
    have hK : IsCompact K := φ.property.2.1.image continuous_fst
    have hKD : K ⊆ D := by
      rintro x ⟨z, hz, rfl⟩
      exact (φ.property.2.2 hz).1
    have hsψ : tsupport ψ ⊆ K := by
      apply closure_minimal _ hK.isClosed
      exact fun x hx => ⟨(x, 0), subset_closure hx, rfl⟩
    have hcψ : HasCompactSupport ψ := hK.of_isClosed_subset (isClosed_tsupport _) hsψ
    have hψint {v : Space n → ℝ} (hv : LocallyIntegrableOn v D volume) :
        Integrable (fun x => v x * ψ x) (volume.restrict D) := by
      have hvK := hv.integrableOn_compact_subset hKD hK
      obtain ⟨M, hM⟩ := hK.bddAbove_image hψ.continuous.norm.continuousOn
      have hKint : IntegrableOn (fun x => v x * ψ x) K := by
        apply (hvK.norm.mul_const M).mono' (hvK.aestronglyMeasurable.mul hψ.continuous.aestronglyMeasurable)
        filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
        change ‖v x * ψ x‖ ≤ _
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hM (mem_image_of_mem _ hx)) (norm_nonneg _)
      refine ((integrableOn_iff_integrable_of_support_subset ?_).mp hKint).mono_measure
        Measure.restrict_le_self
      intro x hx
      by_contra hxK
      exact hx (by simp [image_eq_zero_of_notMem_tsupport (fun h => hxK (hsψ h))])
    have hψmax {v : Space n → ℝ} (hv : LocallyIntegrableOn v D volume) :
        Integrable (fun x => max (v x) 0 * ψ x) (volume.restrict D) := by
      apply (hψint hv).norm.mono'
      · have hm : Continuous (fun t : ℝ => max t 0) := continuous_id.max continuous_const
        exact (hm.comp_aestronglyMeasurable hv.aestronglyMeasurable).mul hψ.continuous.aestronglyMeasurable
      apply ae_of_all
      intro x
      change ‖max (v x) 0 * ψ x‖ ≤ ‖v x * ψ x‖
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs (v x),
        abs_of_nonneg (le_max_right _ _)]
      exact mul_le_mul_of_nonneg_right (max_le (le_abs_self _) (abs_nonneg _)) (norm_nonneg _)
    have hPair := slice_riesz_pairing d hμ h0 ψ hψ hcψ (hsψ.trans hKD) _ _ (hl ψ hψ hcψ (hsψ.trans hKD))
      (hr ψ hψ hcψ (hsψ.trans hKD))
    have hRawPair : (∫ x in D, g x * ψ x) =
        (∫ x in D, r x * ψ x) - ∫ x in D, l x * ψ x := by
      rw [← integral_sub (hψint hloc₂) (hψint hloc₁)]
      apply integral_congr_ae
      filter_upwards [hgEq] with x hx
      change g x * ψ x = r x * ψ x - l x * ψ x
      rw [← hx]
      exact sub_mul _ _ _
    have hSlice (z : U) (hz : z ∈ S) : φ.val z.val = ψ z.val.1 := by
      have ht : z.val.2 = 0 := hz
      change φ.val z.val = φ.val (z.val.1, 0)
      rw [← ht]
    have hPair' : (∫ z : U, φ.val z.val ∂m) = ∫ x in D, g x * ψ x := by
      rw [hRawPair, ← hPair]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (measurable_subtype_coe hT : MeasurableSet S)] with z hz
      exact hSlice z hz
    open Analysis.Internal.PotentialTheory.SmoothFunctionalMeasure in
    rw [integral_add_measure (integrable_restrictSmoothTest m φ) (integrable_restrictSmoothTest mn φ),
      hPair', hnTest φ, hpTest φ, ← integral_add (hψint hg) (hψmax hg.neg)]
    apply integral_congr_ae
    apply ae_of_all
    intro x
    change g x * ψ x + max (-g x) 0 * ψ x = max (g x) 0 * ψ x
    by_cases hx : 0 ≤ g x
    · simp [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
    · rw [max_eq_right (le_of_not_ge hx), max_eq_left (neg_nonneg.mpr (le_of_not_ge hx))]
      ring
  have hmPush : Measure.map (Subtype.val : U → Space n × ℝ) m =
      (Measure.map Subtype.val μ).restrict T := (Measure.restrict_map measurable_subtype_coe hT).symm
  have hambient : Measure.map (Subtype.val : U → Space n × ℝ) m + sliceAtom D (-g) = sliceAtom D g := by
    rw [← hnPush, ← hpPush, ← Measure.map_add _ _ measurable_subtype_coe, hmeq]
  let V : Set (Space n) := {x | g x < 0}
  have hV : MeasurableSet V := measurableSet_lt hgMeas measurable_const
  have hi : Measurable (fun x : Space n => (x, (0 : ℝ))) := measurable_id.prodMk measurable_const
  have hpre : (fun x : Space n => (x, (0 : ℝ))) ⁻¹' (Prod.fst ⁻¹' V) = V := rfl
  have hposV : sliceAtom D g (Prod.fst ⁻¹' V) = 0 := by
    rw [sliceAtom, Measure.map_apply hi (measurable_fst hV), hpre,
      withDensity_apply _ hV]
    apply (lintegral_eq_zero_iff' (ENNReal.measurable_ofReal.comp hgMeas).aemeasurable).2
    filter_upwards [ae_restrict_mem hV] with x hx
    exact ENNReal.ofReal_eq_zero.mpr hx.le
  have hnegV : sliceAtom D (-g) (Prod.fst ⁻¹' V) = 0 := by
    have hh := DFunLike.congr_fun hambient (Prod.fst ⁻¹' V)
    rw [Measure.add_apply, hposV] at hh
    exact (add_eq_zero.mp hh).2
  have hVnull : volume.restrict D V = 0 := by
    rw [sliceAtom, Measure.map_apply hi (measurable_fst hV), hpre,
      withDensity_apply _ hV] at hnegV
    have hz := (lintegral_eq_zero_iff' (ENNReal.measurable_ofReal.comp hgMeas.neg).aemeasurable (f := fun x => ENNReal.ofReal (-g x))).mp hnegV
    have hempty : ∀ᵐ x ∂(volume.restrict D).restrict V, False := by
      filter_upwards [hz, ae_restrict_mem hV] with x hx hxV
      exact (not_lt_of_ge (neg_nonpos.mp (ENNReal.ofReal_eq_zero.mp hx))) hxV
    simpa [ae_iff, Measure.restrict_apply] using hempty
  have hg0 : ∀ᵐ x ∂volume.restrict D, 0 ≤ g x :=
    ae_iff.mpr (by simpa only [not_le] using hVnull)
  have hnegZero : sliceAtom D (-g) = 0 := by
    have hh : (fun x => ENNReal.ofReal ((-g) x)) =ᵐ[volume.restrict D] fun _ => 0 :=
      hg0.mono (fun x hx => ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr hx))
    rw [sliceAtom, withDensity_congr_ae hh]
    change Measure.map _ ((volume.restrict D).withDensity 0) = _
    rw [withDensity_zero, Measure.map_zero]
  have hposEq : sliceAtom D g = sliceAtom D raw := by
    unfold sliceAtom
    congr 1
    exact withDensity_congr_ae (hgEq.symm.mono (fun x hx => congrArg ENNReal.ofReal hx))
  refine ⟨?_, ?_⟩
  · filter_upwards [hg0, hgEq] with x hx he
    change 0 ≤ raw x
    rw [he]
    exact hx
  · simpa only [hmPush, hnegZero, add_zero, hposEq] using hambient

end SliceRieszAtom

section SliceJump

open scoped ENNReal
open Analysis.Internal.Comparison (lowerRegularization_is_lsc_envelope)

/-- Use the capacity witness with a chosen realization of the same potential. -/
private theorem capacity_slice_source {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ)
    (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (d : CapacityDatum n) (u : Space n × ℝ → ℝ)
    (hu : ∀ z : continuation d.domain d.bottom,
      u z.val = compactPotential hn p hp ν Λ ν₁ A d z) :
    ∃ (μ : Measure (continuation d.domain d.bottom)) (G : Space n × ℝ → HilbertVec n),
      IsContinuationMeasure p A d μ ∧
      IsRieszMeasureWith p A (continuation d.domain d.bottom) u G μ ∧
      μ.support ⊆ Subtype.val ⁻¹' d.compactSet ∧
      ENNReal.ofReal (parabolicCapacity hn p hp ν Λ ν₁ A d) = μ (Subtype.val ⁻¹' d.compactSet) ∧
      0 ≤ parabolicCapacity hn p hp ν Λ ν₁ A d := by
  obtain ⟨hc, _, μ, v, hv, hμ, _, hs, hm⟩ :=
    (parabolicCapacity_characterization hn p hp ν Λ ν₁ A d _).mpr rfl
  have hv' := (compactPotential_characterization hn p hp ν Λ ν₁ A d _).mp hv
  have heq : EqOn v u (continuation d.domain d.bottom) := fun z hz =>
    (congrFun hv' ⟨z, hz⟩).trans (hu ⟨z, hz⟩).symm
  obtain ⟨G, hG⟩ := hμ.congr_on heq
  exact ⟨μ, G, ⟨v, fun z => (hv z).1, hμ⟩, hG, hs, hm, hc.1⟩

private theorem capacity_base_finite {n : ℕ} (d : CapacityDatum n) :
    IsFiniteMeasure (volume.restrict d.domain.carrier) :=
  isFiniteMeasure_restrict.mpr
    ((measure_mono (μ := volume) (subset_closure : d.domain.carrier ⊆ _)).trans_lt
      d.domain.isBounded.isCompact_closure.measure_lt_top).ne

private theorem capacity_slice_memLp {n : ℕ} {p : Exponent} {A : StructureOperator n}
    (d : CapacityDatum n)
    {u : Space n × ℝ → ℝ}
    (hu : ∀ z : continuation d.domain d.bottom,
      (u z.val : EReal) = Internal.continuationReduction p A d z ∧ u z.val ∈ Icc 0 d.height)
    {t : ℝ} (ht : d.bottom < t) :
    MemLp (fun x => u (x,t)) 2 (volume.restrict d.domain.carrier) := by
  let : IsFiniteMeasure (volume.restrict d.domain.carrier) := capacity_base_finite d
  let U := continuation d.domain d.bottom
  let i (x : d.domain.carrier) : U := ⟨(x.val,t), x.property, ht⟩
  have hi : Continuous i := (continuous_subtype_val.prodMk continuous_const).subtype_mk _
  have hred : LowerSemicontinuous (Internal.continuationReduction p A d) := by
    apply lowerSemicontinuous_restrict_iff.mpr
    exact (lowerRegularization_is_lsc_envelope U (isOpen_continuation _ _) _).1
  have hmeas : Measurable (fun x : d.domain.carrier => u (x.val,t)) := by
    apply EReal.measurableEmbedding_coe.measurable_comp_iff.mp
    change Measurable (fun x : d.domain.carrier => (u (x.val,t) : EReal))
    convert hred.measurable.comp hi.measurable using 1
    exact funext fun x => (hu (i x)).1
  refine memLp_of_bounded (μ := volume.restrict d.domain.carrier) (a := 0) (b := d.height) ?_
    (aemeasurable_restrict_of_measurable_subtype (f := fun x => u (x,t))
      d.domain.isOpen.measurableSet hmeas).aestronglyMeasurable 2
  exact (ae_restrict_mem d.domain.isOpen.measurableSet).mono fun x hx => (hu (i ⟨x, hx⟩)).2

private theorem slice_pairing_of_L2 {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {m : Measure X} [IsFiniteMeasure m]
    {l : Filter ℝ} {u : ℝ → X → ℝ} {v φ : X → ℝ}
    (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
    (hu : ∀ᶠ t in l, MemLp (u t) 2 m) (hv : MemLp v 2 m)
    (hlim : Tendsto (fun t => eLpNorm (u t - v) 2 m) l (𝓝 0)) :
    Tendsto (fun t => ∫ x, u t x * φ x ∂m) l (𝓝 (∫ x, v x * φ x ∂m)) := by
  obtain ⟨C, hC⟩ := hcφ.exists_bound_of_continuous hφ
  let M : ℝ≥0∞ := m univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)
  have hM : M ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top m univ)
  have hupper : Tendsto (fun t => ENNReal.ofReal C * (eLpNorm (u t - v) 2 m * M)) l (𝓝 0) := by
    have h : Tendsto (fun t => eLpNorm (u t - v) 2 m * M) l (𝓝 (0 * M)) :=
      ENNReal.Tendsto.mul_const hlim (Or.inr hM)
    simpa only [zero_mul, mul_zero] using
      ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) h (Or.inr ENNReal.ofReal_ne_top)
  have hmul {f : X → ℝ} (hf : MemLp f 2 m) :
      Integrable (fun x => f x * φ x) m := by
    apply memLp_one_iff_integrable.mp
    apply (hf.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).of_le_mul (c := C)
      (hf.aestronglyMeasurable.mul hφ.measurable.aestronglyMeasurable)
    exact ae_of_all _ fun x => by
      change ‖f x * φ x‖ ≤ C * ‖f x‖
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hreal := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hupper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hreal
    (Eventually.of_forall fun _ => norm_nonneg _)
  filter_upwards [hu] with t ht
  have hI := hmul (ht.sub hv)
  have hnorm : ENNReal.ofReal ‖(∫ x, u t x * φ x ∂m) - ∫ x, v x * φ x ∂m‖ ≤
      ENNReal.ofReal C * (eLpNorm (u t - v) 2 m * M) := by
    rw [← integral_sub (hmul ht) (hmul hv)]
    simp_rw [← sub_mul]
    calc
      _ ≤ ENNReal.ofReal (∫ x, ‖(u t - v) x * φ x‖ ∂m) :=
        ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)
      _ = eLpNorm (fun x => (u t - v) x * φ x) 1 m := by
        rw [eLpNorm_one_eq_lintegral_eNorm hI.aestronglyMeasurable, ofReal_integral_norm_eq_lintegral_enorm hI]
      _ ≤ ENNReal.ofReal C * eLpNorm (u t - v) 1 m :=
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul hI.aestronglyMeasurable (ae_of_all _ fun x => by
          rw [norm_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)) _
      _ ≤ _ := by
        gcongr
        exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (1 : ℝ≥0∞) ≤ 2)
          (ht.sub hv).aestronglyMeasurable
  have hfin : ENNReal.ofReal C * (eLpNorm (u t - v) 2 m * M) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (ht.sub hv).eLpNorm_ne_top hM)
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp hnorm

private theorem slice_atom_indicator {n : ℕ} {B D : Set (Space n)}
    (hB : MeasurableSet B) (hBD : B ⊆ D) {g f : Space n → ℝ}
    (hf : f =ᵐ[volume.restrict D] B.indicator g) :
    sliceAtom D f = sliceAtom B g := by
  unfold sliceAtom
  congr 1
  rw [withDensity_congr_ae (hf.mono fun x hx => congrArg ENNReal.ofReal hx)]
  have h : (fun x => ENNReal.ofReal (B.indicator g x)) =
      B.indicator (fun x => ENNReal.ofReal (g x)) := by
    funext x
    by_cases hx : x ∈ B <;> simp [hx]
  rw [h, withDensity_indicator hB, Measure.restrict_restrict_of_subset hBD]

private theorem slice_atom_total {n : ℕ} {B : Set (Space n)} {g : Space n → ℝ}
    (hg : IntegrableOn g B volume) (hpos : 0 ≤ᵐ[volume.restrict B] g) :
    sliceAtom B g univ = ENNReal.ofReal (∫ x in B, g x) := by
  have hi : Measurable (fun x : Space n => (x, (0 : ℝ))) := measurable_id.prodMk measurable_const
  rw [sliceAtom, Measure.map_apply hi MeasurableSet.univ,
    preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ofReal_integral_eq_lintegral_ofReal hg hpos]

private theorem slice_mass_of_support {n : ℕ} {U S : Set (Space n × ℝ)} (μ : Measure U)
    (hS : μ.support ⊆ Subtype.val ⁻¹' S) :
    μ (Subtype.val ⁻¹' S) = μ univ := by
  rw [← Measure.restrict_apply_univ, Measure.restrict_eq_self_of_ae_mem
    ((ae_iff.mpr μ.support_mem_ae).mono fun _ hz => hS hz)]

private theorem past_riesz_restrict {n : ℕ} {p : Exponent} {A : StructureOperator n}
    (d : CapacityDatum n) {u v : Space n × ℝ → ℝ} {G H : Space n × ℝ → HilbertVec n}
    {μ η : Measure (continuation d.domain d.bottom)}
    (hμ : IsRieszMeasureWith p A (continuation d.domain d.bottom) u G μ)
    (hη : IsRieszMeasureWith p A (continuation d.domain d.bottom) v H η)
    (heq : EqOn u v (d.domain.carrier ×ˢ Ioo d.bottom 0))
    (hK : d.compactSet ⊆ d.domain.carrier ×ˢ Ioo d.bottom 0) :
    μ.restrict (Subtype.val ⁻¹' d.compactSet) = η.restrict (Subtype.val ⁻¹' d.compactSet) := by
  let V := d.domain.carrier ×ˢ Ioo d.bottom 0
  let U := continuation d.domain d.bottom
  have hV : IsOpen V := d.domain.isOpen.prod isOpen_Ioo
  have hVU : V ⊆ U := Set.prod_mono Subset.rfl Ioo_subset_Ioi_self
  let i : V → U := Set.inclusion hVU
  have hie : MeasurableEmbedding i :=
    (Topology.IsOpenEmbedding.inclusion hVU (hV.preimage continuous_subtype_val)).measurableEmbedding
  have heqae : u =ᵐ[volume.restrict V] v :=
    (ae_restrict_mem hV.measurableSet).mono fun _ hz => heq hz
  have hmeq := ((hμ.restrict hV hVU).congr_value heqae).measure_eq (hη.restrict hV hVU)
  have hmap := congrArg (Measure.map i) hmeq
  rw [hie.map_comap, hie.map_comap] at hmap
  have hrange : Subtype.val ⁻¹' d.compactSet ⊆ range i :=
    fun z hz => ⟨⟨z.val, hK hz⟩, Subtype.ext rfl⟩
  have := congrArg (fun m : Measure U => m.restrict (Subtype.val ⁻¹' d.compactSet)) hmap
  simpa only [Measure.restrict_restrict_of_subset hrange] using this

/-- A pure receiving slice has the constant-height atom and its full spatial mass. -/
theorem _root_.PParabolic.Coefficient.Internal.pure_slice_jump
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Θ : PerronDomain n) (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier)
    (a : ℝ) (ha : 0 < a) (j : {j : ℕ // 0 < j}) :
    let d := CapacityDatum.ofBall (potentialTestData p Θ.carrier Θ.isOpen a ha j.val);
    ∃ μ : Measure (continuation d.domain d.bottom),
      IsContinuationMeasure p A (CapacityDatum.ofBall (receivingSliceData p Θ.carrier Θ.isOpen a ha j)) μ ∧
      Measure.map Subtype.val μ =
        sliceAtom (euclideanBall (n := n) (receivingRadius p j)) (fun _ => a) ∧
      parabolicCapacity hn p hp ν Λ ν₁ A (CapacityDatum.ofBall (receivingSliceData p Θ.carrier Θ.isOpen a ha j)) =
        a * (volume (euclideanBall (n := n) (receivingRadius p j))).toReal := by
  classical
  intro d
  let e := Coefficient.CapacityDatum.ofBall (receivingSliceData p Θ.carrier Θ.isOpen a ha j)
  let B := euclideanBall (n := n) (receivingRadius p j)
  let D := d.domain.carrier
  let U := continuation e.domain e.bottom
  let T : Set (Space n × ℝ) := Prod.snd ⁻¹' ({0} : Set ℝ)
  let r := B.indicator (fun _ => a)
  have hB := (Analysis.isOpen_euclideanBall (n := n) (receivingRadius p j)).measurableSet
  have hT : MeasurableSet (T : Set (Space n × ℝ)) := measurable_snd (measurableSet_singleton _)
  let : IsFiniteMeasure (volume.restrict D) := capacity_base_finite d
  have hb : d.bottom < 0 := by
    have hs : 0 < intrinsicTime j.val := by unfold intrinsicTime; positivity
    change -5 * intrinsicTime j.val < 0
    linarith only [hs]
  obtain ⟨_, pure, _, _, hpure, _, _, _, _, hleft, hright⟩ :=
    slice_trace_identification hn p hp ν Λ ν₁ A Θ hzero a ha j
  obtain ⟨μ, G, hμ, hG, hs, hmass, hc⟩ :=
    capacity_slice_source hn p hp ν Λ ν₁ A e pure hpure
  have hval : ∀ z : U, (pure z.val : EReal) = Internal.continuationReduction p A e z ∧
      pure z.val ∈ Icc 0 e.height := by
    intro z
    rw [hpure z]
    exact ((compactPotential_characterization hn p hp ν Λ ν₁ A e _).mpr rfl) z
  have hLp {t : ℝ} (ht : d.bottom < t) :
      MemLp (fun x => pure (x,t)) 2 (volume.restrict D) :=
    capacity_slice_memLp e hval ht
  have hr : MemLp r 2 (volume.restrict D) := (memLp_const a).indicator hB.nullMeasurableSet
  have hl : MemLp (fun _ : Space n => (0 : ℝ)) 2 (volume.restrict D) := memLp_const 0
  have hneg : ∀ᶠ t in 𝓝[<] (0 : ℝ), MemLp (fun x => pure (x,t)) 2 (volume.restrict D) :=
    by filter_upwards [Ioo_mem_nhdsLT hb] with t ht using hLp ht.1
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), MemLp (fun x => pure (x,t)) 2 (volume.restrict D) :=
    by filter_upwards [self_mem_nhdsWithin] with t ht using hLp (hb.trans ht)
  obtain ⟨_, hatom⟩ := slice_riesz_atom hn p hp ν Λ ν₁ A d pure G μ hG hb
    (fun _ => 0) r (IntegrableOn.locallyIntegrableOn (hl.integrable (by norm_num)))
    (IntegrableOn.locallyIntegrableOn (hr.integrable (by norm_num)))
    (fun φ hφ hcφ _ => slice_pairing_of_L2 hφ.continuous hcφ hneg hl (by
      change Tendsto (fun t => eLpNorm (fun x => pure (x,t) - 0) 2 (volume.restrict D)) _ _
      simpa only [sub_zero] using hleft))
    (fun φ hφ hcφ _ => slice_pairing_of_L2 hφ.continuous hcφ hpos hr hright)
  have hBD : B ⊆ D := fun x hx =>
    (e.subset (show (x,(0 : ℝ)) ∈ e.compactSet from ⟨subset_closure hx, rfl⟩)).1
  have hTμ : ∀ᵐ z ∂Measure.map (Subtype.val : U → Space n × ℝ) μ, z ∈ T := by
    apply (ae_map_iff measurable_subtype_coe.aemeasurable hT).2
    exact (ae_iff.mpr μ.support_mem_ae).mono fun z hz => (hs hz).2
  have hmap : Measure.map (Subtype.val : U → Space n × ℝ) μ = sliceAtom B (fun _ => a) := by
    calc
      _ = (Measure.map (Subtype.val : U → Space n × ℝ) μ).restrict T :=
        (Measure.restrict_eq_self_of_ae_mem hTμ).symm
      _ = sliceAtom D (r - fun _ => 0) := hatom
      _ = _ := slice_atom_indicator hB hBD
        (ae_of_all _ fun x => show r x - 0 = r x from sub_zero _)
  refine ⟨μ, hμ, hmap, ?_⟩
  have hatomMass := congrArg (fun m : Measure (Space n × ℝ) => m univ) hmap
  have hconst : IntegrableOn (fun _ : Space n => a) B volume :=
    (show IntegrableOn (fun _ : Space n => a) D volume from integrable_const a).mono_set hBD
  change Measure.map (Subtype.val : U → Space n × ℝ) μ univ =
    sliceAtom B (fun _ => a) univ at hatomMass
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ,
    slice_atom_total hconst (ae_of_all _ fun _ => ha.le), setIntegral_const, smul_eq_mul, mul_comm]
    at hatomMass
  rw [slice_mass_of_support μ hs, hatomMass] at hmass
  exact (ENNReal.ofReal_eq_ofReal_iff hc (mul_nonneg ha.le ENNReal.toReal_nonneg)).mp hmass

/-- The receiving union preserves the old source and adds the missing height at time zero. -/
theorem _root_.PParabolic.Coefficient.Internal.mixed_slice_jump
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Θ : PerronDomain n) (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier)
    (a : ℝ) (ha : 0 < a) (j : {j : ℕ // 0 < j}) :
    let d := CapacityDatum.ofBall (potentialTestData p Θ.carrier Θ.isOpen a ha j.val);
    ∃ (old : Space n × ℝ → ℝ) (μ μ' : Measure (continuation d.domain d.bottom)),
      (∀ z : continuation d.domain d.bottom, old z.val = compactPotential hn p hp ν Λ ν₁ A
        (CapacityDatum.ofBall (potentialTestData p Θ.carrier Θ.isOpen a ha j.val)) z) ∧
      IsContinuationMeasure p A d μ ∧
      IsContinuationMeasure p A (CapacityDatum.ofBall (receivingUnionData p Θ.carrier Θ.isOpen a ha j)) μ' ∧
      μ'.restrict (Subtype.val ⁻¹' d.compactSet) = μ.restrict (Subtype.val ⁻¹' d.compactSet) ∧
      (Measure.map Subtype.val μ').restrict (Prod.snd ⁻¹' ({0} : Set ℝ)) =
        sliceAtom (euclideanBall (n := n) (receivingRadius p j)) (fun x => a - old (x,0)) ∧
      parabolicCapacity hn p hp ν Λ ν₁ A (CapacityDatum.ofBall (receivingUnionData p Θ.carrier Θ.isOpen a ha j)) =
        parabolicCapacity hn p hp ν Λ ν₁ A
          (CapacityDatum.ofBall (potentialTestData p Θ.carrier Θ.isOpen a ha j.val)) +
        ∫ x in (euclideanBall (n := n) (receivingRadius p j)), a - old (x,0) := by
  classical
  intro d
  let e := Coefficient.CapacityDatum.ofBall (receivingSliceData p Θ.carrier Θ.isOpen a ha j)
  let f := Coefficient.CapacityDatum.ofBall (receivingUnionData p Θ.carrier Θ.isOpen a ha j)
  let B := euclideanBall (n := n) (receivingRadius p j)
  let D := d.domain.carrier
  let U := continuation f.domain f.bottom
  let T : Set (Space n × ℝ) := Prod.snd ⁻¹' ({0} : Set ℝ)
  let s := intrinsicTime j.val
  have hT : MeasurableSet T := measurable_snd (measurableSet_singleton _)
  have hB := (Analysis.isOpen_euclideanBall (n := n) (receivingRadius p j)).measurableSet
  let : IsFiniteMeasure (volume.restrict D) := capacity_base_finite d
  have hs : 0 < s := by dsimp [s, intrinsicTime]; positivity
  have hb : d.bottom < 0 := by change -5 * s < 0; linarith only [hs]
  have hBD : B ⊆ D := fun x hx =>
    (e.subset (show (x,(0 : ℝ)) ∈ e.compactSet from ⟨subset_closure hx, rfl⟩)).1
  obtain ⟨_, _, _, _, _, _, hPast, _, _, _, _, _, _, _, _⟩ :=
    receiving_geometry p Θ.carrier Θ.isOpen a ha j
  have hK : d.compactSet ⊆ D ×ˢ Ioo d.bottom 0 := by
    intro z hz
    refine ⟨(d.subset hz).1, (d.subset hz).2.1, ?_⟩
    have hz' : z.2 ≤ -2 * s := hPast hz
    linarith only [hs, hz']
  obtain ⟨old, _, mixed, hold, _, hmixed, hbefore, hleft, hright, _, _⟩ :=
    slice_trace_identification hn p hp ν Λ ν₁ A Θ hzero a ha j
  obtain ⟨μ, G, hμ, hG, _, hmass, hc⟩ :=
    capacity_slice_source hn p hp ν Λ ν₁ A d old hold
  obtain ⟨μ', H, hμ', hH, hsupport, hmass', hc'⟩ :=
    capacity_slice_source hn p hp ν Λ ν₁ A f mixed hmixed
  have holdSource : μ'.restrict (Subtype.val ⁻¹' d.compactSet) =
      μ.restrict (Subtype.val ⁻¹' d.compactSet) :=
    past_riesz_restrict d hH hG (fun z hz => (hbefore z hz).2) hK
  let l := fun x : Space n => old (x,0)
  let r := (closure B).piecewise (fun _ => a) l
  let g := fun x => a - l x
  have hO (z : continuation d.domain d.bottom) : (old z.val : EReal) = Internal.continuationReduction p A d z ∧
      old z.val ∈ Icc 0 d.height := by
    rw [hold z]
    exact ((compactPotential_characterization hn p hp ν Λ ν₁ A d _).mpr rfl) z
  have hM (z : U) : (mixed z.val : EReal) = Internal.continuationReduction p A f z ∧
      mixed z.val ∈ Icc 0 f.height := by
    rw [hmixed z]
    exact ((compactPotential_characterization hn p hp ν Λ ν₁ A f _).mpr rfl) z
  have hl : MemLp l 2 (volume.restrict D) := capacity_slice_memLp d hO hb
  have hr : MemLp r 2 (volume.restrict D) :=
    MemLp.piecewise isClosed_closure.measurableSet.nullMeasurableSet (memLp_const a) (hl.restrict (closure B)ᶜ)
  have hLp {t : ℝ} (ht : d.bottom < t) :
      MemLp (fun x => mixed (x,t)) 2 (volume.restrict D) :=
    capacity_slice_memLp f hM ht
  have hneg : ∀ᶠ t in 𝓝[<] (0 : ℝ), MemLp (fun x => mixed (x,t)) 2 (volume.restrict D) :=
    by filter_upwards [Ioo_mem_nhdsLT hb] with t ht using hLp ht.1
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), MemLp (fun x => mixed (x,t)) 2 (volume.restrict D) :=
    by filter_upwards [self_mem_nhdsWithin] with t ht using hLp (hb.trans ht)
  obtain ⟨_, hatom⟩ := slice_riesz_atom hn p hp ν Λ ν₁ A d mixed H μ' hH hb l r
    (IntegrableOn.locallyIntegrableOn (hl.integrable (by norm_num)))
    (IntegrableOn.locallyIntegrableOn (hr.integrable (by norm_num)))
    (fun φ hφ hcφ _ => slice_pairing_of_L2 hφ.continuous hcφ hneg hl hleft)
    (fun φ hφ hcφ _ => slice_pairing_of_L2 hφ.continuous hcφ hpos hr hright)
  have hSphere : ∀ᵐ x ∂volume.restrict D, spatialLength x ≠ receivingRadius p j := by
    apply ae_mono Measure.restrict_le_self
    exact ae_iff.mpr (by simpa only [not_not, sub_zero] using
      Analysis.volume_spatialLength_levelSet_eq_zero hn (0 : Space n) (receivingRadius p j))
  have hdelta : r - l =ᵐ[volume.restrict D] B.indicator g := by
    filter_upwards [hSphere] with x hx
    by_cases h : x ∈ closure B
    · have hle : spatialLength x ≤ receivingRadius p j :=
        closure_minimal (fun y hy => (show spatialLength y < _ from hy).le)
          (isClosed_le Analysis.continuous_spatialLength continuous_const) h
      have hxB : x ∈ B := hle.lt_of_ne hx
      simp [r, l, g, h, hxB]
    · have hxB : x ∉ B := fun hxB => h (subset_closure hxB)
      simp [r, l, h, hxB]
  have hslice : (Measure.map (Subtype.val : U → Space n × ℝ) μ').restrict T = sliceAtom B g :=
    hatom.trans (slice_atom_indicator hB hBD hdelta)
  refine ⟨old, μ, μ', hold, hμ, hμ', holdSource, hslice, ?_⟩
  have hg : IntegrableOn g B volume :=
    ((show IntegrableOn (fun _ : Space n => a) D volume from integrable_const a).sub
      (hl.integrable (by norm_num))).mono_set hBD
  have hgpos : 0 ≤ᵐ[volume.restrict B] g :=
    (ae_restrict_mem hB).mono fun x hx => sub_nonneg.mpr (hO ⟨(x,0), hBD hx, hb⟩).2.2
  have hI0 := integral_nonneg_of_ae hgpos
  have hsliceMass := congrArg (fun m : Measure (Space n × ℝ) => m univ) hslice
  change ((Measure.map (Subtype.val : U → Space n × ℝ) μ').restrict T) univ =
    sliceAtom B g univ at hsliceMass
  rw [Measure.restrict_apply_univ, Measure.map_apply measurable_subtype_coe hT,
    slice_atom_total hg hgpos] at hsliceMass
  have hKmass := congrArg (fun m : Measure U => m univ) holdSource
  change (μ'.restrict (Subtype.val ⁻¹' d.compactSet)) univ =
    (μ.restrict (Subtype.val ⁻¹' d.compactSet)) univ at hKmass
  rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ] at hKmass
  have hdisj : Disjoint (Subtype.val ⁻¹' d.compactSet : Set U) (Subtype.val ⁻¹' T) := by
    refine Set.disjoint_left.mpr fun z hz hzT => ?_
    have ht : z.val.2 = 0 := hzT
    exact (hK hz).2.2.ne ht
  have hfsub : f.compactSet ⊆ d.compactSet ∪ T := by
    rintro z (hz | hz)
    · exact Or.inl hz
    · exact Or.inr hz.2
  have hsupport' : μ'.support ⊆ Subtype.val ⁻¹' (d.compactSet ∪ T) :=
    hsupport.trans (preimage_mono hfsub)
  rw [slice_mass_of_support μ' hsupport, ← slice_mass_of_support μ' hsupport',
    preimage_union, measure_union hdisj (measurable_subtype_coe hT), hKmass, ← hmass,
    hsliceMass, ← ENNReal.ofReal_add hc hI0] at hmass'
  exact (ENNReal.ofReal_eq_ofReal_iff hc' (add_nonneg hc hI0)).mp hmass'

/-- The signed capacity difference is the mean fraction of height already received. -/
theorem _root_.PParabolic.Coefficient.Internal.capacity_average_identity
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Θ : PerronDomain n) (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier)
    (a : ℝ) (ha : 0 < a) (j : {j : ℕ // 0 < j}) :
    let d := CapacityDatum.ofBall (potentialTestData p Θ.carrier Θ.isOpen a ha j.val);
    ∃ old : Space n × ℝ → ℝ,
      (∀ z : continuation d.domain d.bottom, old z.val = compactPotential hn p hp ν Λ ν₁ A
        (CapacityDatum.ofBall (potentialTestData p Θ.carrier Θ.isOpen a ha j.val)) z) ∧
      parabolicCapacity hn p hp ν Λ ν₁ A
        (CapacityDatum.ofBall (receivingSliceData p Θ.carrier Θ.isOpen a ha j)) =
        a * (volume (euclideanBall (n := n) (receivingRadius p j))).toReal ∧
      capacityDifferenceWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen a ha j =
        (a * (volume (euclideanBall (n := n) (receivingRadius p j))).toReal)⁻¹ *
          realSliceMass (euclideanBall (n := n) (receivingRadius p j)) old 0 ∧
      capacityDifferenceWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen a ha j ∈ Icc 0 1 := by
  intro d
  let e := CapacityDatum.ofBall (receivingSliceData p Θ.carrier Θ.isOpen a ha j)
  let B := euclideanBall (n := n) (receivingRadius p j)
  let M := a * (volume B).toReal
  obtain ⟨_, _, _, hpure⟩ := pure_slice_jump hn p hp ν Λ ν₁ A Θ hzero a ha j
  obtain ⟨old, _, _, hold, _, _, _, _, hmixed⟩ :=
    mixed_slice_jump hn p hp ν Λ ν₁ A Θ hzero a ha j
  have holdValue (z : continuation d.domain d.bottom) :
      (old z.val : EReal) = Internal.continuationReduction p A d z ∧ old z.val ∈ Icc 0 d.height := by
    rw [hold z]
    exact ((compactPotential_characterization hn p hp ν Λ ν₁ A d _).mpr rfl) z
  have hBD : B ⊆ d.domain.carrier := fun x hx =>
    (e.subset (show (x,(0 : ℝ)) ∈ e.compactSet from ⟨subset_closure hx, rfl⟩)).1
  have hs : 0 < intrinsicTime j.val := by unfold intrinsicTime; positivity
  have hb : d.bottom < 0 := by
    change -5 * intrinsicTime j.val < 0
    linarith only [hs]
  have hB := Analysis.isOpen_euclideanBall (n := n) (receivingRadius p j)
  have hBfinite : volume B < ⊤ :=
    (measure_mono subset_closure).trans_lt
      (Analysis.isBounded_euclideanBall (n := n) (receivingRadius p j)).isCompact_closure.measure_lt_top
  have hρ : 0 < receivingRadius p j := Real.rpow_pos_of_pos hs _
  have hBpos : 0 < volume B := hB.measure_pos volume ⟨0, by
    change spatialLength (0 : Space n) < receivingRadius p j
    simpa [Analysis.spatialLength_eq_norm] using hρ⟩
  have hM : 0 < M := mul_pos ha (ENNReal.toReal_pos hBpos.ne' hBfinite.ne)
  let : IsFiniteMeasure (volume.restrict d.domain.carrier) := capacity_base_finite d
  have hslice : IntegrableOn (fun x => old (x,0)) B volume :=
    IntegrableOn.mono_set ((capacity_slice_memLp d holdValue hb).integrable (by norm_num)) hBD
  have hconst : IntegrableOn (fun _ : Space n => a) B volume :=
    integrableOn_const hBfinite.ne
  have hconstMass : (∫ _ in B, a) = M := by
    simp only [setIntegral_const, measureReal_def, smul_eq_mul, M, mul_comm]
  have hmissing : (∫ x in B, a - old (x,0)) = M - realSliceMass B old 0 := by
    rw [integral_sub hconst hslice, hconstMass]
    rfl
  have hidentity :
      capacityDifferenceWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen a ha j =
        M⁻¹ * realSliceMass B old 0 := by
    rw [difference_term, hpure, hmixed, hmissing, div_eq_inv_mul]
    congr 1
    change _ + M - (_ + (M - realSliceMass B old 0)) = _
    ring
  refine ⟨old, hold, hpure, hidentity, ?_⟩
  have hrange : ∀ᵐ x ∂volume.restrict B, old (x,0) ∈ Icc 0 a :=
    (ae_restrict_mem hB.measurableSet).mono fun x hx =>
      (holdValue ⟨(x,0), hBD hx, hb⟩).2
  have hmass₀ : 0 ≤ realSliceMass B old 0 :=
    integral_nonneg_of_ae (hrange.mono fun _ hx => hx.1)
  have hmass₁ : realSliceMass B old 0 ≤ M :=
    (integral_mono_ae hslice hconst (hrange.mono fun _ hx => hx.2)).trans_eq hconstMass
  rw [hidentity]
  refine ⟨mul_nonneg (inv_nonneg.mpr hM.le) hmass₀, ?_⟩
  calc
    M⁻¹ * realSliceMass B old 0 ≤ M⁻¹ * M := mul_le_mul_of_nonneg_left hmass₁ (inv_nonneg.mpr hM.le)
    _ = 1 := inv_mul_cancel₀ hM.ne'

end SliceJump

section AveragingError

open scoped ENNReal

open Equation.LocalEnergy.Scaling
  (affineSpace affineTime affineSpaceTime affineSpaceTimeHomeomorph)

/-- A uniform oscillation bound controls the normalized slice average. -/
private theorem normalized_slice_average_bound {n : ℕ} {ρ a K : ℝ}
    (hρ : 0 < ρ) (ha : 0 < a) {f : Space n → ℝ}
    (hf : ContinuousOn f (euclideanBall ρ))
    (hrange : ∀ x ∈ euclideanBall ρ, f x ∈ Icc 0 a)
    (hbound : ∀ x ∈ euclideanBall ρ, |f x / a - f 0 / a| ≤ K) :
    |(a * (volume (euclideanBall (n := n) ρ)).toReal)⁻¹ *
      (∫ x in euclideanBall ρ, f x) - f 0 / a| ≤ K := by
  let B := euclideanBall (n := n) ρ
  have hB := Analysis.isOpen_euclideanBall (n := n) ρ
  have hfinite : volume B < ⊤ :=
    (measure_mono subset_closure).trans_lt
      (Analysis.isBounded_euclideanBall (n := n) ρ).isCompact_closure.measure_lt_top
  have hpos : 0 < volume B := hB.measure_pos volume ⟨0, by
    change spatialLength (0 : Space n) < ρ
    simpa [Analysis.spatialLength_eq_norm] using hρ⟩
  have hV : 0 < (volume B).toReal := ENNReal.toReal_pos hpos.ne' hfinite.ne
  have hint : IntegrableOn f B :=
    (integrableOn_const (C := a) hfinite.ne).mono' (hf.aestronglyMeasurable hB.measurableSet)
      ((ae_restrict_mem hB.measurableSet).mono fun x hx => by
        have h := hrange x hx
        simpa only [Real.norm_eq_abs, abs_of_nonneg h.1] using h.2)
  have hconst : IntegrableOn (fun _ : Space n => f 0 / a) B := integrableOn_const hfinite.ne
  have hdiff :
      (a * (volume B).toReal)⁻¹ * (∫ x in B, f x) - f 0 / a =
        (volume B).toReal⁻¹ * (∫ x in B, (f x / a - f 0 / a)) := by
    rw [integral_sub (hint.div_const a) hconst, integral_div, setIntegral_const]
    simp only [measureReal_def, smul_eq_mul]
    field_simp
  have hnorm : |∫ x in B, (f x / a - f 0 / a)| ≤ K * (volume B).toReal := by
    simpa only [Real.norm_eq_abs, measureReal_def] using
      (norm_setIntegral_le_of_norm_le_const_ae (f := fun x => f x / a - f 0 / a) hfinite
        ((ae_restrict_mem hB.measurableSet).mono fun x hx => by
          simpa only [Real.norm_eq_abs] using hbound x hx))
  rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hV)]
  calc
    _ ≤ (volume B).toReal⁻¹ * (K * (volume B).toReal) :=
      mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hV.le)
    _ = K := by field_simp

/-- The receiving averages differ from the normalized values at the origin by a summable series. -/
theorem _root_.PParabolic.Coefficient.Internal.summable_averaging_error
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Θ : PerronDomain n) (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier)
    (a : ℝ) (ha : 0 < a) :
    Summable (fun j => |capacityDifferenceWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen a ha j -
      potentialWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen a ha j|) := by
  let V := euclideanBall (n := n) 2 ×ˢ Ioo (-2 : ℝ) 2
  have hV : IsOpen V := (Analysis.isOpen_euclideanBall _).prod isOpen_Ioo
  have hholder : ∃ (H α : ℝ), 0 < H ∧ 0 < α ∧
      ∀ (F : StructureOperator n) [IsPStructure p ν Λ F] (u : Space n × ℝ → ℝ),
        PParabolic.Coefficient.IsWeakSolution p F V u →
        (∀ᵐ z ∂volume.restrict V, u z ∈ Icc 0 1) →
        ∃ v : Space n × ℝ → ℝ,
          ContinuousOn v V ∧ v =ᵐ[volume.restrict V] u ∧
          ∀ x ∈ euclideanBall (n := n) 1, |v (x,0) - v (0,0)| ≤ H * spatialLength x ^ α := by
    rcases (isWienerExponent_iff n p).mp hp with ⟨_, hsing⟩ | hdeg
    · exact homogeneous_singular_interior_holder hn p hp hsing ν Λ
    · exact homogeneous_degenerate_interior_holder hn p hp hdeg ν Λ
  obtain ⟨H, α, hH, hα, hholder⟩ := hholder
  obtain ⟨C, β, hC, hβ, J, hfit⟩ := receiving_holder_scale_fit hn p hp ν Λ ν₁ A Θ hzero a ha
  let q := (2 : ℝ) ^ (-β)
  have hq : 0 < q := by dsimp [q]; positivity
  have hq₁ : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hβ)
  have hdyadic (j : ℕ) : (2 : ℝ) ^ (-β * j) = q ^ j := by
    rw [← Real.rpow_natCast q]
    exact Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) _ _
  have hdecay : Tendsto (fun j : ℕ => C * q ^ j) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq₁).const_mul C
  have htail : ∀ᶠ j : {j : ℕ // 0 < j} in cofinite, J ≤ j.val ∧ C * q ^ j.val < 1 := by
    have h : ∀ᶠ j : ℕ in cofinite, J ≤ j ∧ C * q ^ j < 1 := by
      rw [Nat.cofinite_eq_atTop]
      exact (eventually_ge_atTop J).and (hdecay.eventually (gt_mem_nhds zero_lt_one))
    exact Subtype.coe_injective.tendsto_cofinite.eventually h
  have hgeom (j : ℕ) : H * (C * q ^ j) ^ α = (H * C ^ α) * (q ^ α) ^ j := by
    have hpow : (q ^ j) ^ α = (q ^ α) ^ j := by
      rw [← Real.rpow_natCast q, ← Real.rpow_natCast (q ^ α),
        ← Real.rpow_mul hq.le, ← Real.rpow_mul hq.le, mul_comm (j : ℝ) α]
    rw [Real.mul_rpow hC.le (pow_nonneg hq.le _), hpow, mul_assoc]
  have hsum : Summable (fun j : ℕ => H * (C * q ^ j) ^ α) :=
    ((summable_geometric_of_lt_one (Real.rpow_nonneg hq.le _)
      (Real.rpow_lt_one hq.le hq₁ hα)).mul_left (H * C ^ α)).congr fun j => (hgeom j).symm
  apply (hsum.comp_injective Subtype.coe_injective).of_norm_bounded_eventually
  filter_upwards [htail] with j hj
  rw [Real.norm_eq_abs, abs_abs]
  obtain ⟨r, hr, old, hold, hmap, hF, hweak, hunit, hratio⟩ := hfit j hj.1
  obtain ⟨prior, hprior, hslice, hpar, hheight⟩ :=
    source_free_slice_neighborhood hn p hp ν Λ ν₁ A Θ hzero a ha j
  let d := CapacityDatum.ofBall (potentialTestData p Θ.carrier Θ.isOpen a ha j.val)
  let s := intrinsicTime j.val
  let U := euclideanBall (n := n) (2 * potentialScale p j.val) ×ˢ Ioo (-s) s
  let B := euclideanBall (n := n) (receivingRadius p j)
  let τ := a ^ (2 - p.val) * r ^ p.val
  let chart := affineSpaceTime (0 : Space n) 0 r τ
  let F := rescaledOperator p A (0 : Space n × ℝ) r a hr ha
  let u := fun z => old (chart z) / a
  have hs : 0 < s := by dsimp [s, intrinsicTime]; positivity
  have hρ : 0 < receivingRadius p j := Real.rpow_pos_of_pos hs _
  have hUV : U ⊆ continuation d.domain d.bottom := by
    intro z hz
    refine ⟨hz.1, ?_⟩
    change -5 * s < z.2
    have ht := hz.2.1
    linarith
  have holdPrior : EqOn old prior U := fun z hz =>
    (hold ⟨z, hUV hz⟩).trans (hprior ⟨z, hUV hz⟩).symm
  have holdCont : ContinuousOn old U := hpar.1.congr holdPrior
  have hchart : Continuous chart :=
    (affineSpaceTimeHomeomorph (0 : Space n) 0 hr (show 0 < τ by dsimp [τ]; positivity)).continuous
  have hmapV : MapsTo chart V U := hmap.mono_left subset_closure
  have huCont : ContinuousOn u V := (holdCont.comp hchart.continuousOn hmapV).div_const a
  let : IsPStructure p ν Λ F := hF
  obtain ⟨v, hv, hvae, hosc⟩ := hholder F u hweak (ae_restrict_mem hV.measurableSet |>.mono hunit)
  -- Both representatives are continuous on the open normalized cylinder.
  have heq : EqOn v u V := Measure.eqOn_open_of_ae_eq hvae hV hv huCont
  have hzeroV : ((0 : Space n), (0 : ℝ)) ∈ V := by
    constructor
    · change spatialLength (0 : Space n) < 2
      simp [Analysis.spatialLength_eq_norm]
    · norm_num
  have hchartSlice (x : Space n) : chart (r⁻¹ • x, 0) = (x, 0) := by
    simp [chart, affineSpaceTime, affineSpace, affineTime, smul_smul, mul_inv_cancel₀ hr.ne']
  have hchartZero : chart (0, 0) = (0, 0) := by simpa using hchartSlice (0 : Space n)
  rw [hdyadic] at hratio
  have hpoint (x : Space n) (hx : x ∈ B) :
      |old (x,0) / a - old (0,0) / a| ≤ H * (C * q ^ j.val) ^ α := by
    let y := r⁻¹ • x
    have hlen : spatialLength y < receivingRadius p j / r := by
      change spatialLength x < receivingRadius p j at hx
      rw [show spatialLength y = spatialLength x / r by
        rw [Analysis.spatialLength_smul, abs_of_pos (inv_pos.mpr hr), div_eq_inv_mul]]
      exact div_lt_div_of_pos_right hx hr
    have hy : y ∈ euclideanBall (n := n) 1 := (hlen.trans_le hratio).trans hj.2
    have hyV : (y, (0 : ℝ)) ∈ V :=
      ⟨(show spatialLength y < 1 from hy).trans (by norm_num), hzeroV.2⟩
    have hxy := hosc y hy
    rw [heq hyV, heq hzeroV] at hxy
    change |old (chart (y,0)) / a - old (chart (0,0)) / a| ≤ _ at hxy
    rw [hchartSlice, hchartZero] at hxy
    exact hxy.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by rw [Analysis.spatialLength_eq_norm]; exact norm_nonneg _)
        (hlen.le.trans hratio) hα.le) hH.le)
  obtain ⟨avg, havg, _, hmean, _⟩ := capacity_average_identity hn p hp ν Λ ν₁ A Θ hzero a ha j
  have hBU : MapsTo (fun x : Space n => (x, (0 : ℝ))) B U :=
    fun x hx => hslice ⟨subset_closure hx, rfl⟩
  have hB := Analysis.isOpen_euclideanBall (n := n) (receivingRadius p j)
  have hcont : ContinuousOn (fun x => old (x, (0 : ℝ))) B :=
    holdCont.comp (continuous_id.prodMk continuous_const).continuousOn hBU
  have hrange (x : Space n) (hx : x ∈ B) : old (x,0) ∈ Icc 0 a := by
    rw [holdPrior (hBU hx)]
    exact hheight _ (hBU hx)
  have havgEq : realSliceMass B avg 0 = ∫ x in B, old (x, (0 : ℝ)) :=
    setIntegral_congr_fun hB.measurableSet fun x hx =>
      (havg ⟨(x,0), hUV (hBU hx)⟩).trans (hold ⟨(x,0), hUV (hBU hx)⟩).symm
  have hpot : potentialWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen a ha j = old (0,0) / a := by
    rw [potentialTermFormula]
    exact congrArg (· / a) (hold _).symm
  rw [hmean, havgEq, hpot]
  exact normalized_slice_average_bound hρ ha hcont hrange hpoint

/-- The summable averaging error preserves divergence at each fixed height. -/
theorem _root_.PParabolic.Coefficient.Internal.difference_series_transfer
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Θ : PerronDomain n) (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier)
    (a : ℝ) (ha : 0 < a) :
    DivergesWienerSeries (capacityDifferenceWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen a ha) ↔
      DivergesWienerSeries (potentialWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen a ha) := by
  let paperIndex (k : ℕ) : {j : ℕ // 0 < j} := ⟨k + 1, Nat.succ_pos k⟩
  let differenceTerm (k : ℕ) :=
    capacityDifferenceWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen a ha (paperIndex k)
  let potentialTerm (k : ℕ) :=
    potentialWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen a ha (paperIndex k)
  let partialSum (f : ℕ → ℝ) (N : ℕ) := Finset.sum (Finset.range N) f
  have hindex : Function.Injective paperIndex := fun _ _ h => Nat.succ.inj (congrArg Subtype.val h)
  have hsum : Summable (fun k => differenceTerm k - potentialTerm k) :=
    ((summable_averaging_error hn p hp ν Λ ν₁ A Θ hzero a ha).comp_injective hindex).of_abs
  obtain ⟨errorSum, herrorSum⟩ := hsum
  have hdiff : Tendsto (fun N => partialSum differenceTerm N - partialSum potentialTerm N)
      atTop (𝓝 errorSum) := by
    simpa only [partialSum, Finset.sum_sub_distrib] using herrorSum.tendsto_sum_nat
  change Tendsto (partialSum differenceTerm) atTop atTop ↔
    Tendsto (partialSum potentialTerm) atTop atTop
  constructor
  · intro h
    simpa only [← sub_eq_add_neg, sub_sub_cancel] using h.atTop_add hdiff.neg
  · intro h
    simpa only [← add_sub_assoc, add_sub_cancel_left] using h.atTop_add hdiff

/-- Reciprocal positive natural heights suffice for the capacity-difference Wiener test. -/
theorem _root_.PParabolic.Coefficient.Internal.reciprocal_capacity_difference_height
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Θ : PerronDomain n) (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier) :
    (∀ (k : ℕ) (hk : 0 < k),
      DivergesWienerSeries (capacityDifferenceWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen
        (1 / (k : ℝ)) (by positivity))) ↔
    (∀ (a : ℝ) (ha : 0 < a),
      DivergesWienerSeries (capacityDifferenceWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen
        a ha)) := by
  constructor
  · intro h a ha
    apply (difference_series_transfer hn p hp ν Λ ν₁ A Θ hzero a ha).mpr
    refine (PParabolic.Coefficient.Internal.potential_reciprocal_height hn p hp ν Λ ν₁ A
      Θ.carrier Θ.isOpen).mpr ?_ a ha
    intro k hk
    exact (difference_series_transfer hn p hp ν Λ ν₁ A Θ hzero (1 / (k : ℝ))
      (by positivity)).mp (h k hk)
  · intro h k hk
    exact h (1 / (k : ℝ)) (by positivity)

end AveragingError

end PParabolic.Coefficient.Internal
