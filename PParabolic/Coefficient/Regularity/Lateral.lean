/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.LipschitzBoundary
public import PParabolic.Capacity.Coefficient.Reference
import PParabolic.Coefficient.Regularity.SingularPositivity
import PParabolic.Coefficient.Regularity.FamilyModulus
import PParabolic.Regularity.Continuity.RepresentativeOverlap
import PParabolic.Regularity.Continuity.LogarithmicClock
import PParabolic.Regularity.Continuity.RawTruncationEnergy
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.BoundaryMeasurable
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.CutoffEnergy
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.CutoffProfile
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.DualTestIntegrability
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.EntropyAction
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.GraphDualDensity
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.OriginalLiftWeak
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.WeightedEntropyTimeChainUnconditional
import PParabolic.Analysis.SmoothApproximation.SpatialSectionsNorm
import PParabolic.Existence.Resolutivity.Dirichlet.OrderedLiftComparison.EnergyObjects
public import PParabolic.FunctionSpaces.ParabolicSobolev.FluxDual
import PParabolic.Equation.Weak.Testing.TestDerivatives

/-! For bounded structural solutions on bounded open Lipschitz cylinders with smooth lifted lateral data, the signed truncations have a persistent exterior lower bound. In dimension at least two and the Wiener exponent range, intrinsic contraction yields the prescribed lateral values. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff InnerProductSpace

namespace PParabolic.Coefficient.Internal

open Continuity (cube IsClockSupersolutionWith exists_isClockSupersolutionWith_logarithmic)
open Equation.LocalEnergy.Scaling (affineSpace affineSpaceTime affineTime scaledGradient)
open Equation.Internal.LocalEnergy.Scaling (scaledValue)
open Regularity.Internal.LocalEnergy.Degenerate
  (measureToPointBackwardCylinder measureToPointBackwardNestedCylinder
    measureToPointBackwardLowSet measureToPointBackwardRadius measureToPointBackwardLevel)
open Regularity.Internal.Resolutivity.Regularity (dr86Cube_eq_ball logarithmic_clock)
open Regularity.Internal.LocalEnergy.Weak (affineSpace_volume_image)
open Equation.LocalEnergy.Weak (cylinderMeasure)
open FunctionSpaces (spatialMeasure)


/-- Low-set decay on the upper half of a fixed window when the clock is quadratic. -/
private theorem exists_quadratic_window_low_set_local (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    (hp : p.val = 2) {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ)
    (β : ℝ) (hβ : 0 < β) (hβ1 : β ≤ 1) :
    ∃ C > 0, ∀ (m : ℕ), 1 ≤ m → ∀ (L₀ s S : ℝ), 0 < L₀ → 2*L₀^(2-p.val) ≤ S →
      let D := Metric.ball (0 : Space n) 8
      let Q := spaceTimeCylinder (Metric.ball (0 : Space n) 16) s (s+S)
      let W := spaceTimeCylinder D (s+S/2) (s+S)
      ∀ (U : Set (Space n × ℝ)) (A : StructureOperator n) [IsPStructure p ν Λ A]
        (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
        Q ⊆ U → PParabolic.Coefficient.IsWeakSupersolutionWith p A U u G →
        (∀ᵐ z ∂volume.restrict Q, 0 ≤ u z) →
        (∀ᵐ t ∂volume.restrict (Ioo s (s+S)), β*(volume D).toReal ≤
          (volume {x | x ∈ D ∧ L₀ < u (x,t)}).toReal) →
        volume (W ∩ {z | u z < L₀/(2:ℝ)^m}) ≤ ENNReal.ofReal
          (C*S*(m:ℝ)^(-((p.val-1)/p.val))) := by
  obtain ⟨C₀,hC₀,henergy⟩ := Coefficient.Internal.exists_forward_band_energy_on_log_window n hn p hν hΛ
  let D := Metric.ball (0 : Space n) 8
  let V := (volume D).toReal
  have hDf : volume D ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDf
  have hV : 0 < V := ENNReal.toReal_pos (Metric.measure_ball_pos volume _ (by norm_num)).ne' hDf
  let H := 16*(1+β⁻¹)*(n:ℝ)
  let E := 2*C₀/V
  let K := (2*H)^(p.val/(p.val-1))*E^(1/(p.val-1))
  let C₁ := (V/2)*K^((p.val-1)/p.val)
  have hH : 0 < H := by dsimp only [H]; positivity
  have hE : 0 < E := by dsimp only [E]; positivity
  have hC₁ : 0 < C₁ := by dsimp only [C₁,K]; positivity
  refine ⟨C₁, hC₁, ?_⟩
  intro m hm L₀ s S hL₀ hLS D' Q W U A _ u G hQU hu hnon hfrac
  have hS : 0 < S := (mul_pos (by norm_num) (Real.rpow_pos_of_pos hL₀ _)).trans_le hLS
  have hDcl : closure D ⊆ Metric.ball (0 : Space n) 16 :=
    Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (by norm_num))
  have hDW : W ⊆ Q := Set.prod_mono (subset_closure.trans hDcl)
    (Ioo_subset_Ioo_left (by linarith : s ≤ s+S/2))
  have hraw := (hu.restrict (Metric.isOpen_ball.prod isOpen_Ioo) (hDW.trans hQU)).1.rawEnergy
  have hnonW := ae_mono (Measure.restrict_mono hDW le_rfl) hnon
  have hvol : (volume.restrict W).real univ = V*S/2 := by
    change (volume.restrict (spaceTimeCylinder D (s+S/2) (s+S))).real univ = _
    rw [← show cylinderMeasure D (s+S/2) (s+S) = volume.restrict (spaceTimeCylinder D (s+S/2) (s+S))
      from Measure.prod_restrict _ _]
    rw [Measure.real, Regularity.Internal.dr64_cylinderMeasure_univ_export,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith : 0 ≤ (s+S)-(s+S/2))]
    change V*((s+S)-(s+S/2)) = _
    ring
  have hEb (j : ℕ) (_hj : j < m) :
      let l := L₀/(2:ℝ)^j
      Integrable (fun z => ‖Coefficient.Internal.deficitGradient l u G z‖^p.val) (volume.restrict W) ∧
        (∫ z in W, ‖Coefficient.Internal.deficitGradient l u G z‖^p.val) ≤ C₀*l^p.val*S := by
    let l := L₀/(2:ℝ)^j
    have hl : 0 < l := by dsimp only [l]; positivity
    have hlL : l ≤ L₀ := div_le_self hL₀.le (one_le_pow₀ (by norm_num))
    have ht : l^(2-p.val) ≤ S :=
      (Real.rpow_le_rpow hl.le hlL (sub_nonneg.mpr hp.le)).trans
        ((le_mul_of_one_le_left (Real.rpow_nonneg hL₀.le _) (by norm_num : (1:ℝ) ≤ 2)).trans hLS)
    have hpow : l^2 = l^p.val*l^(2-p.val) := by
      rw [← Real.rpow_add hl, show p.val+(2-p.val) = 2 by ring, Real.rpow_two]
    exact henergy s S l hS hl (hpow ▸ mul_le_mul_of_nonneg_left ht (Real.rpow_nonneg hl.le _))
      U A u G hQU hu hnon
  have hSlice (j : ℕ) (_hj : j < m) :
      let l := L₀/(2:ℝ)^j
      ∀ᵐ t ∂volume.restrict (Ioo (s+S/2) (s+S)),
        (l/2)*(spatialMeasure D).real {x | u (x,t) < L₀/(2:ℝ)^(j+1)} ≤
          H * ∫ x in {x | L₀/(2:ℝ)^(j+1) ≤ u (x,t) ∧ u (x,t) < l}, ‖G (x,t)‖ ∂spatialMeasure D := by
    let l := L₀/(2:ℝ)^j
    have hl : 0 < l := by dsimp only [l]; positivity
    have hlL : l ≤ L₀ := div_le_self hL₀.le (one_le_pow₀ (by norm_num))
    have hhalf : L₀/(2:ℝ)^(j+1) = l/2 := by rw [pow_succ, ← div_div]
    obtain ⟨b,_,hb,huni⟩ := Coefficient.Internal.exists_log_window_exhaustion s hS
    rw [← huni, ae_restrict_iUnion_iff]
    intro i
    have htSub : Icc (s+S/2) (b i) ⊆ Ioo s (s+S) := fun t ht =>
      ⟨(by linarith : s < s+S/2).trans_le ht.1, ht.2.trans_lt (hb i).2⟩
    have hloc : closure D ×ˢ Icc (s+S/2) (b i) ⊆ U := (Set.prod_mono hDcl htSub).trans hQU
    let : IsFiniteMeasure (volume.restrict (Ioo (S/8) (b i))) :=
      isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
    have hEn := hu.1.rawEnergy.2.2 D Metric.isOpen_ball Metric.isBounded_ball.isCompact_closure
      (s+S/2) (b i) (hb i).1 hloc
    have hfrac' := ae_mono (Measure.restrict_mono (Ioo_subset_Ioo (by linarith : s ≤ s+S/2)
      (hb i).2.le) le_rfl) hfrac
    filter_upwards [Coefficient.Internal.strict_slice_band_bound_radius_eight hn hl hlL hβ hβ1 hEn hfrac',
      Analysis.Internal.ae_memLp_sections p hEn.gradient_memLp] with t ht htG
    change (l/2)*(volume.restrict D).real {x | u (x,t) < L₀/(2:ℝ)^(j+1)} ≤ _
    rw [hhalf]
    have hLow : (volume.restrict D).real {x | u (x,t) < l/2} ≤
        (volume.restrict D).real {x | u (x,t) ≤ l/2} :=
      measureReal_mono (fun x (hx : u (x,t) < l/2) => hx.le) (measure_ne_top _ _)
    refine (mul_le_mul_of_nonneg_left hLow (by positivity)).trans (ht.trans ?_)
    exact mul_le_mul_of_nonneg_left (setIntegral_mono_set (htG.norm.integrable p.q_one_lt.le).integrableOn
      (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun x (hx : l/2 < u (x,t) ∧ u (x,t) < l) => ⟨hx.1.le,hx.2⟩)) hH.le
  have hmass (j : ℕ) (hj : j < m) :
      let l := L₀/(2:ℝ)^j
      Integrable (fun z => ‖if u z < l then -G z else 0‖^p.val) (volume.restrict W) ∧
        (∫ z in W, ‖if u z < l then -G z else 0‖^p.val) ≤
          E*l^p.val*(volume.restrict W).real univ := by
    let l := L₀/(2:ℝ)^j
    obtain ⟨hi,hb⟩ := hEb j hj
    refine ⟨hi, hb.trans_eq ?_⟩
    rw [hvol]
    dsimp only [E]
    field_simp [hV.ne']
  have hlow := Regularity.Internal.Resolutivity.Regularity.dr87_complete
    (by omega : 1 ≤ n) p (0 : Space n) 8 (s+S/2) (s+S) L₀ H E
    (by norm_num) (by linarith) hL₀ hH hE m (by omega) u G hraw hnonW hSlice hmass
  change (volume.restrict W).real (W ∩ {z | u z < L₀/(2:ℝ)^m}) ≤
    (K/(m:ℝ))^((p.val-1)/p.val) * (volume.restrict W).real univ at hlow
  have hWm : MeasurableSet W := Metric.isOpen_ball.measurableSet.prod measurableSet_Ioo
  rw [Measure.real, Measure.restrict_apply' hWm, inter_eq_left.mpr inter_subset_left, hvol] at hlow
  have hfin : volume (W ∩ {z | u z < L₀/(2:ℝ)^m}) ≠ ⊤ :=
    ne_top_of_le_ne_top (Metric.isBounded_ball.prod
      (Metric.isBounded_Ioo (s+S/2) (s+S))).measure_lt_top.ne (measure_mono inter_subset_left)
  rw [← ENNReal.ofReal_toReal hfin]
  apply ENNReal.ofReal_le_ofReal (hlow.trans_eq ?_)
  rw [Real.div_rpow (by dsimp only [K]; positivity) (Nat.cast_nonneg m),
    Real.rpow_neg (Nat.cast_nonneg m)]
  dsimp only [C₁]
  ring

/-- A positive time dilation preserves the quadratic growth constants up to its time factor,
independently of the normalization of the solution height. -/
private theorem quadratic_affine_supersolution_local {n : ℕ} {p : Exponent} (hp : p.val = 2)
    {ν Λ : ℝ} {A : StructureOperator n} [IsPStructure p ν Λ A]
    {U : Set (Space n × ℝ)} {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hu : PParabolic.Coefficient.IsWeakSupersolutionWith p A U u G) {q s : ℝ} (hq : 0 < q) (hs : 0 < s) :
    ∃ B : StructureOperator n, IsPStructure p (s*ν) (s*Λ) B ∧
      PParabolic.Coefficient.IsWeakSupersolutionWith p B (affineSpaceTime 0 0 1 s ⁻¹' U)
        (scaledValue 0 0 1 s q u) (scaledGradient 0 0 1 s q G) := by
  let z₀ : Space n × ℝ := (0,0)
  let B := positiveTimedAffineOperator p A z₀ 1 q s one_pos hq hs
  have hm : positiveAffineTimeMultiplier p 1 q s one_pos hq hs = s := by
    change s / (q^(2-p.val)*(1:ℝ)^p.val) = s
    simp [hp]
  have hB : IsPStructure p (s*ν) (s*Λ) B := by
    simpa only [hm] using isPStructure_timedAffineOperator (p := p) (A := A)
      (ν := ν) (Λ := Λ) z₀ one_pos hq hs
  have hz : positiveAffineSource z₀ 1 q s (0 : Space n × ℝ → ℝ) one_pos hq hs = 0 := by
    funext z
    exact mul_zero _
  refine ⟨B,hB,?_⟩
  simpa only [hz] using (isWeakSupersolutionWith_affine_iff
    (p := p) (A := A) (ν := ν) (Λ := Λ) z₀ one_pos hq hs).mpr hu

private def LateralDonor {n : ℕ} (β S : ℝ) (u : Space n × ℝ → ℝ) : Prop :=
  ∀ᵐ t ∂volume.restrict (Ioo 0 S),
    β * (volume (Metric.ball (0 : Space n) 4)).toReal ≤
      (volume {x | x ∈ Metric.ball (0 : Space n) 4 ∧ 1/2 < u (x,t)}).toReal

/-- For nonnegative structural weak supersolutions on the buffered radius-sixteen cylinder, a
persistent superlevel fraction at height one half on the radius-four ball gives an
almost-everywhere positive lower bound on the radius-two ball over a terminal open interval. -/
private def HasLateralReceiver (n : ℕ) (p : Exponent) (ν Λ β : ℝ) : Prop :=
  ∃ S a η : ℝ, a ∈ Ioo 0 S ∧ η ∈ Ioo 0 1 ∧
    ∀ (U : Set (Space n × ℝ)) (A : StructureOperator n) [IsPStructure p ν Λ A]
      (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
      closure (Metric.ball (0 : Space n) 16) ×ˢ Icc 0 S ⊆ U →
      PParabolic.Coefficient.IsWeakSupersolutionWith p A U u G →
      (∀ᵐ z ∂volume.restrict (spaceTimeCylinder (Metric.ball (0 : Space n) 16) 0 S), 0 ≤ u z) →
      LateralDonor β S u →
      ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (Metric.ball (0 : Space n) 2) a S), η ≤ u z

/-- The logarithmic singular receiver with a persistent exterior lower bound. -/
private theorem singular_lateral_receiver (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    (hp : p.val < 2) {ν Λ γ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ)
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1) : HasLateralReceiver n p ν Λ γ := by
  let δ : ℝ := 1/2
  have hδ : 0 < δ := by norm_num [δ]
  have hn₁ : 1 ≤ n := by omega
  have hpq : 0 < 2-p.val := sub_pos.mpr hp
  obtain ⟨dmax, hdmax, hforward⟩ := Coefficient.Internal.exists_forward_lower_of_average_trace n hn p hν hΛ
  obtain ⟨β,hβ,_,hreceive⟩ := Coefficient.Internal.exists_log_window_receiver n hn p (mul_pos hδ hν) (mul_pos hδ hΛ)
  let D (r : ℝ) := cube (n := n) r 0
  have hball {r : ℝ} (hr : 0 < r) : D r = Metric.ball (0 : Space n) r := dr86Cube_eq_ball hn₁ hr _
  have hVol (r : ℝ) (hr : 0 < r) : 0 < volume.real (D r) := by
    rw [measureReal_def, hball hr]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos volume _ hr).ne' Metric.isBounded_ball.measure_lt_top.ne
  have hVfin (r : ℝ) (hr : 0 < r) : volume (D r) ≠ ⊤ := by
    rw [hball hr]
    exact Metric.isBounded_ball.measure_lt_top.ne
  let γ' := γ * volume.real (D 4) / volume.real (D 8)
  have hγ' : 0 < γ' := div_pos (mul_pos hγ (hVol 4 (by norm_num))) (hVol 8 (by norm_num))
  have hγ'₁ : γ' ≤ 1 := (div_le_one (hVol 8 (by norm_num))).mpr
    ((mul_le_of_le_one_left (hVol 4 (by norm_num)).le (hγ₁.trans (by norm_num))).trans
      (measureReal_mono (fun x hx i => (hx i).trans_le (by norm_num : (4:ℝ) ≤ 8))
        (hVfin 8 (by norm_num))))
  obtain ⟨C,hC,hBand⟩ :=
    Coefficient.Internal.exists_log_window_low_set n hn p hp (mul_pos hδ hν) (mul_pos hδ hΛ) γ' hγ' hγ'₁
  let q := (p.val-1)/p.val
  have hq : 0 < q := div_pos (sub_pos.mpr p.one_lt) p.pos
  have hlimit : Tendsto (fun j : ℕ => (j:ℝ)^(-q)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hq).comp tendsto_natCast_atTop_atTop
  have hbound : ∀ᶠ j : ℕ in atTop, (j:ℝ)^(-q) < β * volume.real (D 8)/(2*C) :=
    hlimit.eventually (gt_mem_nhds (div_pos (mul_pos hβ (hVol 8 (by norm_num))) (by positivity)))
  obtain ⟨J, hJpos, hJ⟩ := ((eventually_ge_atTop (1:ℕ)).and hbound).exists
  have hJ' : C*2*(J:ℝ)^(-q) ≤ β * volume.real (D 8) := by
    have hh := (lt_div_iff₀ (by positivity : 0 < 2*C)).mp hJ
    linarith only [hh]
  let ell : ℝ := 1/2
  have hell : 0 < ell := by norm_num [ell]
  have hell₁ : ell < 1 := by norm_num [ell]
  let σ := ell / (2:ℝ)^(J+1)
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hσ₁ : σ < 1 := (div_le_self hell.le (one_le_pow₀ (by norm_num))).trans_lt hell₁
  let d := min dmax (δ/(2*((4:ℝ)^p.val * σ^(2-p.val))))
  have hd : 0 < d := lt_min hdmax (by positivity)
  have hd' : d ≤ dmax := min_le_left _ _
  have hsmall : (4:ℝ)^p.val*d*σ^(2-p.val) < δ := by
    let B := (4:ℝ)^p.val*σ^(2-p.val)
    have hB : 0 < B := by dsimp [B]; positivity
    have hb : d ≤ δ/(2*B) := min_le_right _ _
    have hb' : d*(2*B) ≤ δ := (le_div_iff₀ (by positivity)).mp hb
    change (4:ℝ)^p.val*d*σ^(2-p.val) < δ
    have heq : (4:ℝ)^p.val*d*σ^(2-p.val) = d*B := by dsimp [B]; ring
    rw [heq]
    linarith only [hb', hδ]
  let τ₀ := Real.log (δ / ((4:ℝ)^p.val*d*σ^(2-p.val)))
  have hτ₀ : 0 < τ₀ := Real.log_pos ((one_lt_div (by positivity)).mpr hsmall)
  let k₀ := ell * Real.exp (τ₀/(2-p.val))
  let H := k₀^(2-p.val)
  have hk₀ : 0 < k₀ := mul_pos hell (Real.exp_pos _)
  have hH : 0 < H := Real.rpow_pos_of_pos hk₀ _
  let k := k₀/(2:ℝ)^J
  have hk : 0 < k := by dsimp [k]; positivity
  have hkH : k^(2-p.val) ≤ H := Real.rpow_le_rpow hk.le
    (div_le_self hk₀.le (one_le_pow₀ (by norm_num))) hpq.le
  let ε := Real.exp (-τ₀-2*H)
  let η := (1/2:ℝ)*σ*Real.exp (-2*H/(2-p.val))
  have hε : ε ∈ Ioo 0 1 := ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩
  have hη : η ∈ Ioo 0 1 := by
    refine ⟨by dsimp [η]; positivity, ?_⟩
    have hexp : Real.exp (-2*H/(2-p.val)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hpq.le)
    exact (mul_le_of_le_one_right (by positivity) hexp).trans_lt (by linarith)
  refine ⟨δ, (1-ε)*δ, η, ⟨mul_pos (sub_pos.mpr hε.2) hδ, ?_⟩, hη, ?_⟩
  · have := mul_pos hε.1 hδ
    linarith only [this]
  intro U A hA u G huRoom hu hnon hdonorReal
  let : IsPStructure p ν Λ A := hA
  have hroom : closure (D 16) ×ˢ Icc 0 δ ⊆ U := by
    rw [hball (by norm_num : (0:ℝ) < 16)]
    exact huRoom
  have hnon : ∀ᵐ z ∂volume.restrict (D 16 ×ˢ Ioo 0 δ), 0 ≤ u z := by
    rw [hball (by norm_num : (0:ℝ) < 16)]
    exact hnon
  have hsubD {r : ℝ} (hr : r ≤ 16) : D r ⊆ D 16 :=
    fun x hx i => (hx i).trans_le hr
  have hdonor : ∀ᵐ t ∂volume.restrict (Ioo 0 δ),
      ENNReal.ofReal γ * volume (D 4) ≤ volume {x ∈ D 4 | ell < u (x,t)} := by
    filter_upwards [hdonorReal] with t ht
    have hfin : volume {x ∈ D 4 | ell < u (x,t)} ≠ ⊤ :=
      measure_ne_top_of_subset (fun _ hx => hx.1) (hVfin 4 (by norm_num))
    rw [← ENNReal.ofReal_toReal hfin,
      ← ENNReal.ofReal_toReal (hVfin 4 (by norm_num)), ← ENNReal.ofReal_mul hγ.le]
    apply ENNReal.ofReal_le_ofReal
    rwa [hball (by norm_num : (0:ℝ) < 4)]
  have hOpenRoom : D 16 ×ˢ Ioo 0 δ ⊆ U := (Set.prod_mono subset_closure Ioo_subset_Icc_self).trans hroom
  obtain ⟨B,_,_,hB,hwC,hwnon,_,_⟩ := exists_isClockSupersolutionWith_logarithmic (ν := ν) (Λ := Λ)
    hn₁ A hp 1 1 δ one_pos one_pos hδ 0 0 hu (by
      rw [mul_one, Real.one_rpow, Real.one_rpow, mul_one, mul_one, zero_add]
      exact hOpenRoom)
  let V := D 16 ×ˢ Ioi (0 : ℝ)
  let w (z : Space n × ℝ) := Real.exp (z.2/(2-p.val))*u (z.1,δ*(1-Real.exp (-z.2)))
  let Gw (z : Space n × ℝ) := Real.exp (z.2/(2-p.val)) • G (z.1,δ*(1-Real.exp (-z.2)))
  let Bδ : StructureOperator n := fun z ξ => δ • B z ξ
  let : IsPStructure p (δ*ν) (δ*Λ) Bδ := hB
  have hw₀ : ∀ᵐ z ∂volume.restrict V, 0 ≤ w z := by
    simpa only [Real.one_rpow, mul_one, one_mul, inv_one, zero_add, one_smul] using
      hwnon (by simpa only [Real.one_rpow, mul_one, zero_add] using hnon)
  have hwC' : IsClockSupersolutionWith p Bδ V w Gw (2-p.val)⁻¹ := by
    simpa only [Real.one_rpow, mul_one, one_mul, inv_one, zero_add, one_smul] using hwC
  have hw := hwC'.to_isWeakSupersolutionWith (ν := δ*ν) (Λ := δ*Λ) (inv_nonneg.mpr hpq.le) hw₀
  have hsub : spaceTimeCylinder (D 16) τ₀ (τ₀+2*H) ⊆ V :=
    Set.prod_mono Subset.rfl (fun _ hz => hτ₀.trans hz.1)
  have hw₀' : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (D 16) τ₀ (τ₀+2*H)), 0 ≤ w z :=
    ae_mono (Measure.restrict_mono hsub le_rfl) hw₀
  have hDensity := Coefficient.Internal.logarithmic_donor_density hn₁ p hp u (S := 2*H) hδ hell
    (le_refl ell) hγ hτ₀ hdonor
  have hball16 := hball (r := 16) (by norm_num)
  have hball8 := hball (r := 8) (by norm_num)
  have hDensity' : ∀ᵐ t ∂volume.restrict (Ioo τ₀ (τ₀+2*H)),
      γ' * (volume (Metric.ball (0 : Space n) 8)).toReal ≤
        (volume {x | x ∈ Metric.ball (0 : Space n) 8 ∧ k₀ < w (x,t)}).toReal := by
    rw [← hball8]
    exact hDensity
  have hLow₀ := hBand J hJpos k₀ τ₀ (2*H) hk₀ le_rfl V Bδ w Gw
    (by simpa only [hball16] using hsub) hw
    (by simpa only [hball16] using hw₀') hDensity'
  have hLow : volume.real {z ∈ D 8 ×ˢ Ioo (τ₀+H) (τ₀+H+H) | w z < k} ≤
      β * H * volume.real (D 8) := by
    have hdbl : (2*H)/2 = H := by ring
    have hsum : τ₀+2*H = τ₀+H+H := by ring
    have he : {z ∈ D 8 ×ˢ Ioo (τ₀+H) (τ₀+H+H) | w z < k} =
        (spaceTimeCylinder (Metric.ball (0 : Space n) 8) (τ₀+(2*H)/2) (τ₀+2*H)) ∩
          {z | w z < k} := by
      rw [hdbl, hsum, spaceTimeCylinder, ← hball8]
      rfl
    rw [he, measureReal_def]
    have hf := ENNReal.toReal_mono ENNReal.ofReal_ne_top hLow₀
    rw [ENNReal.toReal_ofReal (by positivity)] at hf
    apply hf.trans
    have hg := mul_le_mul_of_nonneg_right hJ' hH.le
    calc
      _ = C*2*(J:ℝ)^(-q)*H := by dsimp [q]; ring
      _ ≤ β * volume.real (D 8) * H := hg
      _ = _ := by ring
  obtain ⟨a,b,ha,hab,hb,hfloor⟩ :=
    hreceive Bδ w Gw hw hw₀ (τ₀+H) H k (by positivity) hk hkH hLow
  have hroom4 : closure (D 4) ×ˢ Icc 0 (0+δ) ⊆ U := by
    rw [zero_add]
    exact (Set.prod_mono (closure_mono (hsubD (by norm_num : (4:ℝ) ≤ 16))) Subset.rfl).trans hroom
  obtain ⟨τ,hτ,ht,hphy,_,htrace'⟩ := Coefficient.Internal.exists_log_segment_physical_slice hn₁ hu 0
    (r := 1) (M := 1) hδ one_pos one_pos (hτ₀.trans_le (le_add_of_nonneg_right hH.le) |>.trans_le ha)
    hab (by simpa only [mul_one] using hroom4)
    (by simpa only [inv_one, one_mul, one_smul, zero_add] using hfloor)
  have hτrange : τ₀ + H ≤ τ ∧ τ ≤ τ₀+2*H := ⟨ha.trans hτ.1.le, by linarith [hb,hτ.2]⟩
  let t := δ*(1-Real.exp (-τ))
  let M₀ := σ*Real.exp (-(τ-τ₀)/(2-p.val))
  have hM₀ : 0 < M₀ := mul_pos hσ (Real.exp_pos _)
  have h₀ : M₀ = Real.exp (-τ/(2-p.val))*k/2 := by
    dsimp only [M₀, σ, k, k₀]
    rw [show -(τ-τ₀)/(2-p.val) = -τ/(2-p.val)+τ₀/(2-p.val) by ring, Real.exp_add, pow_succ]
    ring
  have hclock := logarithmic_clock (M := 1) (ρ := 1) (s := 0)
    p.one_lt hp hδ hell hσ hd one_pos one_pos hsmall hτrange
  dsimp only at hclock
  rcases hclock with ⟨_,_,_,_,hwindow,hheight,_,_,hend⟩
  have hwin : t ≤ (1-ε)*δ := by
    simpa only [Real.one_rpow, mul_one, zero_add, τ₀, H, k₀, ε, t] using hwindow
  have hheight' : η ≤ M₀/2 := by simpa only [Real.one_rpow, mul_one, zero_add, τ₀, H, k₀, η, M₀] using hheight
  let T := M₀^(2-p.val)*(4:ℝ)^p.val
  have hend' : t+T*d = δ := by
    rw [show T*d = d*M₀^(2-p.val)*(4:ℝ)^p.val from
      mul_comm _ _ |>.trans (mul_assoc _ _ _).symm]
    simpa only [Real.one_rpow, mul_one, zero_add, t, M₀, τ₀] using hend
  have ht' : t ∈ Ioo 0 δ := by simpa only [zero_add, t] using ht
  have hfloor' : ∀ᵐ x ∂volume.restrict (D 4), M₀ ≤ u (x,t) := by
    rw [h₀, mul_div_assoc]
    simpa only [mul_one, one_mul, zero_add, t] using hphy
  have htrace'' : Tendsto (fun h : ℝ => (ENNReal.ofReal h)⁻¹ * ∫⁻ v in Ioo 0 h,
      eLpNorm (fun x => u (x,t+v)-u (x,t)) 1 (volume.restrict (D 4))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_add, mul_one, t] using htrace'
  rw [← hball (by norm_num : (0:ℝ) < 2)]
  exact Coefficient.Internal.forward_from_selected_slice ht'.1.le hM₀ hwin hheight' hend'
    (by simpa only [zero_add] using hroom4) hnon hfloor' htrace''
    (hforward A U u G 0 t 4 M₀ d (by norm_num) hM₀ hd hd') hu


/-- Use the fixed quadratic clock to shrink the low set and then apply the backward receiver. -/
private theorem quadratic_lateral_receiver (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    (hp : p.val = 2) {ν Λ γ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ)
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1) : HasLateralReceiver n p ν Λ γ := by
  let D (r : ℝ) := Metric.ball (0 : Space n) r
  have hVol (r : ℝ) (hr : 0 < r) : 0 < (volume (D r)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume _ hr).ne' Metric.isBounded_ball.measure_lt_top.ne
  have hVfin (r : ℝ) : volume (D r) ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
  let γ' := γ * (volume (D 4)).toReal / (volume (D 8)).toReal
  have hγ' : 0 < γ' := div_pos (mul_pos hγ (hVol 4 (by norm_num))) (hVol 8 (by norm_num))
  have hγ'₁ : γ' ≤ 1 := (div_le_one (hVol 8 (by norm_num))).mpr
    ((mul_le_of_le_one_left ENNReal.toReal_nonneg hγ₁).trans
      (ENNReal.toReal_mono (hVfin 8) (measure_mono (Metric.ball_subset_ball (by norm_num)))))
  obtain ⟨C,hC,hLow⟩ := exists_quadratic_window_low_set_local n hn p hp hν hΛ γ' hγ' hγ'₁
  obtain ⟨β,hβ,_,hFloor⟩ := Coefficient.Internal.exists_backward_lower_iteration_on_backward n hn p hν hΛ
    (1/2) 1 (by norm_num) (by norm_num) one_pos
  let q := (p.val-1)/p.val
  have hq : 0 < q := div_pos (sub_pos.mpr p.one_lt) p.pos
  have hlimit : Tendsto (fun j : ℕ => (j:ℝ)^(-q)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hq).comp tendsto_natCast_atTop_atTop
  have hbound : ∀ᶠ j : ℕ in atTop, (j:ℝ)^(-q) < β * (volume (D 8)).toReal/(2*C) :=
    hlimit.eventually (gt_mem_nhds (div_pos (mul_pos hβ (hVol 8 (by norm_num))) (by positivity)))
  obtain ⟨J,hJ,hsmall⟩ := ((eventually_ge_atTop (1:ℕ)).and hbound).exists
  have hsmall' : C*128*(J:ℝ)^(-q) ≤ β * ((volume (D 8)).toReal * 64) := by
    have hh := (lt_div_iff₀ (by positivity : 0 < 2*C)).mp hsmall
    linarith only [hh]
  let k := (1/2:ℝ)/(2:ℝ)^J
  have hk : 0 < k := by dsimp [k]; positivity
  have hk₁ : k ≤ 1/2 := div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
  refine ⟨128, 92, k/2, by norm_num, ⟨by linarith, by linarith⟩, ?_⟩
  intro U A _ u G hroom hu hnon hfrac
  have hden : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 128),
      γ' * (volume (D 8)).toReal ≤
        (volume {x | x ∈ D 8 ∧ (1/2:ℝ) < u (x,t)}).toReal := by
    filter_upwards [hfrac] with t ht
    have hset : {x | x ∈ D 4 ∧ (1/2:ℝ) < u (x,t)} ⊆ {x | x ∈ D 8 ∧ (1/2:ℝ) < u (x,t)} :=
      fun x hx => ⟨Metric.ball_subset_ball (by norm_num) hx.1, hx.2⟩
    rw [show γ' * (volume (D 8)).toReal = γ * (volume (D 4)).toReal from
      div_mul_cancel₀ _ (hVol 8 (by norm_num)).ne']
    exact ht.trans (ENNReal.toReal_mono
      (measure_ne_top_of_subset (fun _ hx => hx.1) (hVfin 8)) (measure_mono hset))
  have hW : spaceTimeCylinder (D 16) 0 128 ⊆ U :=
    (Set.prod_mono subset_closure Ioo_subset_Icc_self).trans hroom
  have hBad := hLow J hJ (1/2) 0 128 (by norm_num) (by norm_num [hp])
    U A u G (by simpa only [zero_add] using hW) hu
    (by simpa only [zero_add] using hnon) (by simpa only [zero_add] using hden)
  have hBad128 : volume (spaceTimeCylinder (D 8) 64 128 ∩ {z | u z < k}) ≤
      ENNReal.ofReal (C * 128 * (J:ℝ)^(-q)) := by
    simpa only [D,k,q,zero_add,show (128:ℝ)/2 = 64 by norm_num] using hBad
  have hV64 : volume (spaceTimeCylinder (D 8) 64 128) =
      ENNReal.ofReal ((volume (D 8)).toReal * 64) := by
    rw [spaceTimeCylinder, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo,
      show (128:ℝ)-64 = 64 by norm_num,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hVfin 8)]
  have hBad' : volume (spaceTimeCylinder (D 8) 64 128 ∩ {z | u z < k}) ≤
      ENNReal.ofReal β * volume (spaceTimeCylinder (D 8) 64 128) := by
    rw [hV64, ← ENNReal.ofReal_mul hβ.le]
    exact hBad128.trans (ENNReal.ofReal_le_ofReal hsmall')
  obtain ⟨B,hB,hvWeak⟩ := quadratic_affine_supersolution_local hp (ν := ν) (Λ := Λ) hu hk one_pos
  let : IsPStructure p ν Λ B := by simpa only [one_mul] using hB
  let v (z : Space n × ℝ) := k⁻¹ * u z
  let vG (z : Space n × ℝ) := k⁻¹ • G z
  have hid : affineSpaceTime (0 : Space n) 0 1 1 = id := by
    funext z
    change (0 + (1:ℝ) • z.1, 0 + 1*z.2) = z
    simp
  have hvWeak' : PParabolic.Coefficient.IsWeakSupersolutionWith p B U v vG := by
    change PParabolic.Coefficient.IsWeakSupersolutionWith p B
      (affineSpaceTime (0 : Space n) 0 1 1 ⁻¹' U)
      (fun z => k⁻¹ * u (affineSpaceTime 0 0 1 1 z))
      (fun z => ((1:ℝ)/k) • G (affineSpaceTime 0 0 1 1 z)) at hvWeak
    simpa only [hid, preimage_id, id_eq, one_div, v, vG] using hvWeak
  have hball {r : ℝ} (hr : 0 < r) : cube (n := n) r 0 = D r :=
    dr86Cube_eq_ball (by omega : 1 ≤ n) hr _
  have hQ : measureToPointBackwardCylinder (0 : Space n) 128 8 p =
      spaceTimeCylinder (D 8) 64 128 := by
    change cube (n := n) 8 0 ×ˢ Ioo (128-(8:ℝ)^p.val) 128 = _
    rw [hball (by norm_num : (0:ℝ) < 8), hp, Real.rpow_two]
    norm_num [spaceTimeCylinder]
  have hN : measureToPointBackwardNestedCylinder (0 : Space n) 128 8 p 0 =
      spaceTimeCylinder (D 8) 64 128 := by
    rw [← hQ]
    norm_num [measureToPointBackwardNestedCylinder,measureToPointBackwardRadius,
      measureToPointBackwardCylinder]
  have hcl : closure (measureToPointBackwardCylinder (0 : Space n) 128 8 p) ⊆ U := by
    rw [hQ,spaceTimeCylinder,closure_prod_eq,closure_Ioo (by norm_num : (64:ℝ) ≠ 128)]
    exact (Set.prod_mono (closure_mono (Metric.ball_subset_ball (by norm_num)))
      (Icc_subset_Icc_left (by norm_num))).trans hroom
  have hvnon : ∀ᵐ z ∂volume.restrict (measureToPointBackwardCylinder (0 : Space n) 128 8 p),
      0 ≤ v z := by
    rw [hQ]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (Set.prod_mono (Metric.ball_subset_ball (by norm_num))
        (Ioo_subset_Ioo_left (by norm_num))) hnon] with z hz
    exact mul_nonneg (inv_nonneg.mpr hk.le) hz
  have hvbad : measureToPointBackwardLowSet (0 : Space n) 128 8 p v 0 1 (1/2) 0 =
      spaceTimeCylinder (D 8) 64 128 ∩ {z | u z < k} := by
    have hlevel : measureToPointBackwardLevel 0 1 (1/2) 0 = 1 := by
      norm_num [measureToPointBackwardLevel]
    ext z
    simp only [measureToPointBackwardLowSet,hN,hlevel,mem_ofPred_eq,mem_inter_iff,v]
    rw [← div_eq_inv_mul, div_lt_iff₀ hk, one_mul]
  have hres := hFloor B U hu.1.isOpen 0 128 8 0 (by norm_num) hcl v vG hvWeak' hvnon
    (by rw [hN,hvbad]; exact hBad')
  have hresSub : spaceTimeCylinder (D 2) 92 128 ⊆
      measureToPointBackwardCylinder (0 : Space n) 128 (3*8/4) p := by
    change D 2 ×ˢ Ioo 92 128 ⊆ cube (n := n) (3*8/4) 0 ×ˢ Ioo (128-(3*8/4:ℝ)^p.val) 128
    rw [hball (by norm_num : (0:ℝ) < 3*8/4), hp, Real.rpow_two,
      show (128:ℝ)-(3*8/4)^2 = 92 by norm_num]
    exact Set.prod_mono (Metric.ball_subset_ball (by norm_num)) Subset.rfl
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hresSub hres] with z hz
  change 0 + 1/2*1 ≤ k⁻¹ * u z at hz
  rw [← div_eq_inv_mul, le_div_iff₀ hk] at hz
  linarith

/-- Turn arbitrarily small a.e. collar errors into boundary attainment. -/
private theorem tendsto_lateral_of_ae_collars {n : ℕ} {U : Set (Space n × ℝ)}
    (hU : IsOpen U) {w v : Space n × ℝ → ℝ}
    (hv : ContinuousOn v U) (hvw : v =ᵐ[volume.restrict U] w)
    (ζ : Space n × ℝ) (datum : ℝ)
    (hcollar : ∀ ε > 0, ∃ V : Set (Space n × ℝ), IsOpen V ∧ ζ ∈ V ∧
      ∀ᵐ z ∂volume.restrict (V ∩ U), |w z - datum| ≤ ε) :
    Tendsto v (𝓝[U] ζ) (𝓝 datum) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨V, hV, hζ, hbound⟩ := hcollar (ε/2) (by positivity)
  have heq : v =ᵐ[volume.restrict (V ∩ U)] w :=
    ae_restrict_of_ae_restrict_of_subset inter_subset_right hvw
  have hp := Regularity.Internal.eqOn_overlap_and_bounds_of_continuous_representatives.2.1
    (V ∩ U) w v (datum-ε/2) (datum+ε/2) (hV.inter hU)
    (hv.mono inter_subset_right) heq (hbound.mono fun z hz => by
      obtain ⟨hl, hr⟩ := abs_le.mp hz
      exact ⟨by linarith, by linarith⟩)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hζ), self_mem_nhdsWithin] with z hz hzU
  obtain ⟨hl, hr⟩ := hp z ⟨hz, hzU⟩
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private theorem affine_space_image_ball {n : ℕ} (x : Space n) {r : ℝ}
    (hr : 0 < r) (R : ℝ) :
    affineSpace x r '' Metric.ball (0 : Space n) R = Metric.ball x (r*R) := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [Metric.mem_ball, dist_eq_norm, sub_zero] at hz
    rw [Metric.mem_ball, dist_eq_norm]
    have heq : affineSpace x r z - x = r • z := by simp [affineSpace]
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_lt_mul_of_pos_left hz hr
  · intro hy
    refine ⟨r⁻¹ • (y-x), ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, sub_zero, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hr)]
      rw [inv_mul_lt_iff₀ hr]
      simpa only [Metric.mem_ball, dist_eq_norm, mul_comm] using hy
    · simp [affineSpace, smul_smul, hr.ne', add_sub_cancel]


private theorem affine_preimage_collar {n : ℕ} (x : Space n) (s : ℝ)
    {r τ : ℝ} (hr : 0 < r) (hτ : 0 < τ) (R l e : ℝ) :
    affineSpaceTime x s r τ ⁻¹'
        (spaceTimeCylinder (Metric.ball x (r*R)) (s+τ*l) (s+τ*e)) =
      spaceTimeCylinder (Metric.ball (0 : Space n) R) l e := by
  ext ⟨y,t⟩
  change affineSpace x r y ∈ Metric.ball x (r*R) ∧ s+τ*t ∈ Ioo (s+τ*l) (s+τ*e) ↔
    y ∈ Metric.ball 0 R ∧ t ∈ Ioo l e
  have heq : affineSpace x r y - x = r • y := by simp [affineSpace]
  simp only [Metric.mem_ball, dist_eq_norm, heq, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
    mul_lt_mul_iff_right₀ hr, sub_zero, mem_Ioo, add_lt_add_iff_left, mul_lt_mul_iff_right₀ hτ]

private def ExteriorFractionAt {n : ℕ} (D : Set (Space n)) (x : Space n) (β R : ℝ) : Prop :=
  ∀ r ∈ Ioo 0 R, β * (volume (Metric.ball x r)).toReal ≤
    (volume (Metric.ball x r \ D)).toReal

/-- A Lipschitz graph supplies a coordinate ball of fixed relative radius on its exterior. -/
private theorem metric_exterior_fraction_of_lipschitz {n : ℕ} {D : Set (Space n)}
    (hDL : Analysis.HasLipschitzBoundary D) (x : Space n) (hx : x ∈ frontier D) :
    ∃ β R, 0 < β ∧ β ≤ 1 ∧ 0 < R ∧ ExteriorFractionAt D x β R := by
  obtain ⟨R, hR, e, he, K, g, hg, hg₀, hgraph⟩ := hDL x hx
  let L := HilbertVec.ofVecL n
  let C := max 1 ‖L‖
  let K' : ℝ := K
  let α := 1 / (4 * C * (2 * K' + 1))
  have hC : 1 ≤ C := le_max_left _ _
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hK : 0 ≤ K' := K.coe_nonneg
  have hα : 0 < α := by dsimp [α]; positivity
  have hαeq : (2 * K' + 1) * (C * α) = 1/4 := by
    dsimp only [α]
    field_simp
  have hCa : C * α ≤ 1/4 := by
    calc
      C * α ≤ (2 * K' + 1) * (C * α) := by
        exact le_mul_of_one_le_left (by positivity) (by linarith)
      _ = 1/4 := hαeq
  have hα₁ : α ≤ 1/4 := (le_mul_of_one_le_left hα.le hC).trans hCa
  refine ⟨α^n, R, pow_pos hα _, pow_le_one₀ hα.le (hα₁.trans (by norm_num)), hR, ?_⟩
  intro r hr
  have hr₀ : 0 < r := hr.1
  let c := x - (r/2) • e.toVec
  have htovec : ‖e.toVec‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).2
    intro i
    exact (PiLp.norm_apply_le e i).trans he.le
  have hsub : Metric.ball c (α*r) ⊆ Metric.ball x r \ D := by
    intro y hy
    have hyc : ‖y-c‖ < α*r := by simpa only [Metric.mem_ball, dist_eq_norm] using hy
    have hyx : y-x = (y-c) - (r/2) • e.toVec := by dsimp [c]; abel
    have hspace : ‖(r/2) • e.toVec‖ ≤ r/2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ r/2)]
      exact mul_le_of_le_one_right (by positivity) htovec
    have hball : y ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm, hyx]
      have htri := norm_sub_le (y-c) ((r/2) • e.toVec)
      linarith only [htri, hspace, hyc, mul_le_mul_of_nonneg_right hα₁ hr₀.le, hr₀]
    refine ⟨hball, ?_⟩
    let w := L (y-c)
    have hw : ‖w‖ < C * α * r := by
      calc
        ‖w‖ ≤ ‖L‖ * ‖y-c‖ := L.le_opNorm _
        _ ≤ C * ‖y-c‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
        _ < C * α * r := by rw [mul_assoc]; exact mul_lt_mul_of_pos_left hyc (by positivity)
    have hw₄ : ‖w‖ < r/4 := hw.trans_le (by linarith [mul_le_mul_of_nonneg_right hCa hr.1.le])
    have hv : HilbertVec.ofVec (y-x) = w - (r/2) • e := by
      rw [← HilbertVec.ofVecL_apply, hyx, map_sub, map_smul]
      simp only [HilbertVec.ofVecL_apply, HilbertVec.ofVec_toVec, w, L]
    have hne : ‖(r/2) • e‖ = r/2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ r/2), he, mul_one]
    have hchart : ‖HilbertVec.ofVec (y-x)‖ < R := by
      rw [hv]
      linarith [norm_sub_le w ((r/2) • e), hr.2]
    have hi : inner ℝ e w ≤ ‖w‖ := by
      simpa only [he, one_mul] using real_inner_le_norm e w
    have hiabs : |inner ℝ e w| ≤ ‖w‖ := by
      simpa only [he, one_mul] using abs_real_inner_le_norm e w
    have htan : Analysis.Internal.tangentialPart e (w - (r/2) • e) =
        Analysis.Internal.tangentialPart e w := by
      rw [Analysis.Internal.tangentialPart, Analysis.Internal.tangentialPart,
        inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he]
      simp only [one_pow, mul_one, sub_smul]
      abel
    have htn : ‖Analysis.Internal.tangentialPart e w‖ ≤ 2 * ‖w‖ := by
      rw [Analysis.Internal.tangentialPart]
      have h := norm_sub_le w (inner ℝ e w • e)
      rw [norm_smul, Real.norm_eq_abs, he, mul_one] at h
      linarith
    have hglo : -(2 * K' * ‖w‖) ≤ g (Analysis.Internal.tangentialPart e w) := by
      have hh := hg.dist_le_mul (Analysis.Internal.tangentialPart e w) 0
      rw [hg₀, Real.dist_eq, sub_zero, dist_zero_right] at hh
      have hh' := (abs_le.mp hh).1
      change -(K' * ‖Analysis.Internal.tangentialPart e w‖) ≤ _ at hh'
      linarith [mul_le_mul_of_nonneg_left htn hK]
    have hsmall : (2 * K' + 1) * ‖w‖ < r/4 := by
      calc
        _ < (2 * K' + 1) * (C * α * r) := mul_lt_mul_of_pos_left hw (by positivity)
        _ = r/4 := by rw [← mul_assoc, hαeq]; ring
    intro hyD
    have hgt := (hgraph y hchart).mp hyD
    rw [hv, htan, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he,
      one_pow, mul_one] at hgt
    linarith
  have hfin : volume (Metric.ball x r \ D) ≠ ⊤ :=
    measure_ne_top_of_subset sdiff_subset Metric.isBounded_ball.measure_lt_top.ne
  have hvol : volume (Metric.ball c (α*r)) =
      ENNReal.ofReal (α^n) * volume (Metric.ball x r) := by
    rw [Measure.addHaar_ball_mul_of_pos volume c hα, Measure.addHaar_ball_center volume x]
    simp
  have hm := ENNReal.toReal_mono hfin (measure_mono hsub)
  rw [hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hα.le _)] at hm
  exact hm

private def LateralReceivers (p : Exponent) : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ {ν Λ β : ℝ}, 0 < ν → 0 < Λ → 0 < β → β ≤ 1 →
    HasLateralReceiver n p ν Λ β

/-- Normalize the complemented truncation and use the persistent exterior fraction. -/
private theorem lateral_exterior_step {n : ℕ} (p : Exponent) {ν Λ β R₀ S a η : ℝ}
    (hreceive : ∀ (U : Set (Space n × ℝ)) (A : StructureOperator n) [IsPStructure p ν Λ A]
      (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
      closure (Metric.ball (0 : Space n) 16) ×ˢ Icc 0 S ⊆ U →
      PParabolic.Coefficient.IsWeakSupersolutionWith p A U u G →
      (∀ᵐ z ∂volume.restrict (spaceTimeCylinder (Metric.ball (0 : Space n) 16) 0 S), 0 ≤ u z) →
      LateralDonor β S u →
      ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (Metric.ball (0 : Space n) 2) a S), η ≤ u z)
    {D : Set (Space n)} {x : Space n} (hden : ExteriorFractionAt D x β R₀)
    (A : StructureOperator n) [IsPStructure p ν Λ A]
    {U : Set (Space n × ℝ)} {w : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hw : PParabolic.Coefficient.IsWeakSubsolutionWith p A U w G)
    (hzero : ∀ z ∈ U, z.1 ∉ D → w z = 0)
    (s r μ : ℝ) (hr : 0 < r) (hr₀ : 4*r < R₀) (hμ : 0 < μ)
    : let τ := μ^(2-p.val)*r^p.val
    let Q := spaceTimeCylinder (Metric.ball x (16*r)) s (s+τ*S)
    (closure (Metric.ball x (16*r)) ×ˢ Icc s (s+τ*S) ⊆ U) →
    (∀ᵐ z ∂volume.restrict Q, w z ≤ μ) →
    ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (Metric.ball x (2*r)) (s+τ*a) (s+τ*S)),
      w z ≤ (1-η)*μ := by
  intro τ Q hQU hupper
  have hτ : 0 < τ := mul_pos (Real.rpow_pos_of_pos hμ _) (Real.rpow_pos_of_pos hr _)
  let z₀ : Space n × ℝ := (x,s)
  let Φ := affineSpaceTime x s r τ
  let A' := rescaledOperator p A z₀ r μ hr hμ
  let U' := Φ ⁻¹' U
  let v := scaledValue x s r τ μ (fun z => μ-w z)
  let G' := scaledGradient x s r τ μ (-G)
  let Q' := spaceTimeCylinder (Metric.ball (0 : Space n) 16) 0 S
  let T := spaceTimeCylinder (Metric.ball x (2*r)) (s+τ*a) (s+τ*S)
  let T' := spaceTimeCylinder (Metric.ball (0 : Space n) 2) a S
  have hpreQ : Φ ⁻¹' Q = Q' := by
    simpa [Φ, Q, Q', mul_comm r 16] using affine_preimage_collar x s hr hτ 16 0 S
  have hpreT : Φ ⁻¹' T = T' := by
    simpa [Φ, T, T', mul_comm r 2] using affine_preimage_collar x s hr hτ 2 a S
  have hv : ∀ z, v z = μ⁻¹*(μ-w (Φ z)) := fun _ => rfl
  have hnon : ∀ᵐ z ∂volume.restrict Q', 0 ≤ v z := by
    have hf := (ae_affine_preimage_iff z₀ hr hτ Q (fun z => w z ≤ μ)).2 hupper
    change ∀ᵐ z ∂volume.restrict (Φ ⁻¹' Q), w (Φ z) ≤ μ at hf
    rw [hpreQ] at hf
    exact hf.mono fun z hz => by rw [hv]; exact mul_nonneg (inv_nonneg.mpr hμ.le) (sub_nonneg.mpr hz)
  let : IsPStructure p ν Λ A' := isPStructure_rescaledOperator p ν Λ A z₀ r μ hr hμ
  have hweak : PParabolic.Coefficient.IsWeakSupersolutionWith p A' U' v G' := by
    have hsource : ∀ (hτ' : 0 < τ),
        positiveAffineSource z₀ r μ τ (- (0 : Space n × ℝ → ℝ)) hr hμ hτ' = 0 := by
      intro hτ'
      funext y
      simp only [positiveAffineSource_eq_affineSource, affineSource, Pi.zero_apply,
        neg_zero, mul_zero]
    have hcomp := hw.const_sub (ν := ν) (Λ := Λ) μ
    have h := (isWeakSupersolutionWith_rescaled_iff (ν := ν) (Λ := Λ) z₀ hr hμ).2 hcomp
    change PParabolic.Coefficient.IsWeakSupersolutionWith p A' U' v G'
      (positiveAffineSource z₀ r μ τ (- (0 : Space n × ℝ → ℝ)) hr hμ _) at h
    rw [hsource] at h
    exact h
  let B := Metric.ball (0 : Space n) 4
  let E := B \ (affineSpace x r ⁻¹' D)
  have hBimg : affineSpace x r '' B = Metric.ball x (4*r) := by
    simpa [B, mul_comm r 4] using affine_space_image_ball x hr 4
  have hEimg : affineSpace x r '' E = Metric.ball x (4*r) \ D := by
    rw [← hBimg]
    ext y
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, ha.1, rfl⟩, ha.2⟩
    · rintro ⟨⟨a, ha, rfl⟩, hd⟩
      exact ⟨a, ⟨ha, hd⟩, rfl⟩
  have hmass := hden (4*r) ⟨by positivity, hr₀⟩
  rw [← hEimg, ← hBimg, affineSpace_volume_image x r hr, affineSpace_volume_image x r hr,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _)] at hmass
  have hdensity : β*(volume B).toReal ≤ (volume E).toReal := by
    rw [mul_left_comm] at hmass
    exact (mul_le_mul_iff_right₀ (pow_pos hr n)).mp hmass
  have hfrac : ∀ᵐ t ∂volume.restrict (Ioo 0 S), β*(volume B).toReal ≤
      (volume {y | y ∈ B ∧ 1/2 < v (y,t)}).toReal := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Ioo 0 S))] with t ht
    have hsub : E ⊆ {y | y ∈ B ∧ 1/2 < v (y,t)} := by
      intro y hy
      refine ⟨hy.1, ?_⟩
      have hyQ' : (y,t) ∈ Q' := ⟨Metric.ball_subset_ball (by norm_num) hy.1, ht⟩
      have hyQ : Φ (y,t) ∈ Q := by rwa [← hpreQ] at hyQ'
      rw [hv, hzero _ (hQU ⟨subset_closure hyQ.1, Ioo_subset_Icc_self hyQ.2⟩) hy.2, sub_zero, inv_mul_cancel₀ hμ.ne']
      norm_num
    have hBsub : {y | y ∈ B ∧ 1/2 < v (y,t)} ⊆ B := fun _ hz => hz.1
    exact hdensity.trans (ENNReal.toReal_mono
      ((Metric.isBounded_ball (x := (0 : Space n)) (r := 4)).subset
        hBsub).measure_lt_top.ne (measure_mono hsub))
  have hroom' : closure (Metric.ball (0 : Space n) 16) ×ˢ Icc 0 S ⊆ U' := by
    intro z hz
    apply hQU
    refine ⟨?_, ?_⟩
    · have hcont : Continuous (affineSpace x r) := by
        change Continuous (fun y : Space n => x + r • y)
        fun_prop
      have himg : affineSpace x r '' Metric.ball (0 : Space n) 16 = Metric.ball x (16*r) := by
        simpa [mul_comm] using affine_space_image_ball x hr 16
      rw [← himg]
      exact image_closure_subset_closure_image hcont ⟨z.1, hz.1, rfl⟩
    · change s ≤ s+τ*z.2 ∧ s+τ*z.2 ≤ s+τ*S
      exact ⟨le_add_of_nonneg_right (mul_nonneg hτ.le hz.2.1),
        add_le_add_right (mul_le_mul_of_nonneg_left hz.2.2 hτ.le) s⟩
  have hfloor := hreceive U' A' v G' hroom' hweak hnon hfrac
  apply (ae_affine_preimage_iff z₀ hr hτ T (fun z => w z ≤ (1-η)*μ)).1
  change ∀ᵐ z ∂volume.restrict (Φ ⁻¹' T), w (Φ z) ≤ (1-η)*μ
  rw [hpreT]
  filter_upwards [hfloor] with z hz
  rw [hv, le_inv_mul_iff₀ hμ] at hz
  linarith only [hz]


/-- Iterate open collars, keeping the lateral time inside each terminal receiving interval. -/
private theorem exterior_vanishing {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hReceivers : LateralReceivers p) {ν Λ β R₀ : ℝ}
    (hν : 0 < ν) (hΛ : 0 < Λ) (hβ : 0 < β) (hβ₁ : β ≤ 1) (hR₀ : 0 < R₀)
    {D : Set (Space n)} (ζ : Space n × ℝ) (hden : ExteriorFractionAt D ζ.1 β R₀)
    (A : StructureOperator n) [IsPStructure p ν Λ A]
    {U : Set (Space n × ℝ)} {w : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hw : PParabolic.Coefficient.IsWeakSubsolutionWith p A U w G)
    (hzero : ∀ z ∈ U, z.1 ∉ D → w z = 0) (hζ : ζ ∈ U)
    (M : ℝ) (hM : 0 < M) (hupper : ∀ᵐ z ∂volume.restrict U, w z ≤ M) :
    ∀ ε > 0, ∃ V : Set (Space n × ℝ), IsOpen V ∧ ζ ∈ V ∧ V ⊆ U ∧
      ∀ᵐ z ∂volume.restrict V, w z ≤ ε := by
  obtain ⟨S, a, η, ha, hη, hreceive⟩ := hReceivers n hn hν hΛ hβ hβ₁
  have hS : 0 < S := ha.1.trans ha.2
  let θ := 1-η
  have hθ : 0 < θ := sub_pos.mpr hη.2
  have hθ₁ : θ < 1 := sub_lt_self _ hη.1
  have hstep {V : Set (Space n × ℝ)} (hV : IsOpen V) (hζV : ζ ∈ V) (hVU : V ⊆ U)
      {μ : ℝ} (hμ : 0 < μ) (hb : ∀ᵐ z ∂volume.restrict V, w z ≤ μ) :
      ∃ V' : Set (Space n × ℝ), IsOpen V' ∧ ζ ∈ V' ∧ V' ⊆ U ∧
        ∀ᵐ z ∂volume.restrict V', w z ≤ θ*μ := by
    obtain ⟨δ, hδ, hδV⟩ := Metric.isOpen_iff.mp hV ζ hζV
    let C := μ^(2-p.val)*S
    have hC : 0 < C := mul_pos (Real.rpow_pos_of_pos hμ _) hS
    let rmax := (δ/C)^(p.val⁻¹)
    have hmax : 0 < rmax := Real.rpow_pos_of_pos (div_pos hδ hC) _
    have hmaxp : rmax^p.val = δ/C := by
      dsimp [rmax]
      rw [← Real.rpow_mul (div_pos hδ hC).le, inv_mul_cancel₀ p.pos.ne', Real.rpow_one]
    let r := min (min (δ/16) (R₀/4)) rmax / 2
    have hr : 0 < r := div_pos (lt_min (lt_min (by positivity) (by positivity)) hmax) (by norm_num)
    have hrsmall : r < min (δ/16) (R₀/4) := by
      have hh := min_le_left (min (δ/16) (R₀/4)) rmax
      dsimp [r] at hr ⊢
      linarith
    have hrmax : r < rmax := by
      have hh := min_le_right (min (δ/16) (R₀/4)) rmax
      dsimp [r] at hr ⊢
      linarith
    have hrspace : 16*r < δ := by linarith [hrsmall.trans_le (min_le_left (δ/16) (R₀/4))]
    have hrden : 4*r < R₀ := by linarith [hrsmall.trans_le (min_le_right (δ/16) (R₀/4))]
    let τ := μ^(2-p.val)*r^p.val
    have hτ : 0 < τ := mul_pos (Real.rpow_pos_of_pos hμ _) (Real.rpow_pos_of_pos hr _)
    have hτS : τ*S < δ := by
      have hh := Real.rpow_lt_rpow hr.le hrmax p.pos
      rw [hmaxp, lt_div_iff₀ hC] at hh
      calc
        τ*S = r^p.val*C := by dsimp [τ,C]; ring
        _ < δ := hh
    let s := ζ.2 - τ*((a+S)/2)
    let K := closure (Metric.ball ζ.1 (16*r)) ×ˢ Icc s (s+τ*S)
    have hmid : a < (a+S)/2 ∧ (a+S)/2 < S := by constructor <;> linarith [ha.2]
    have hsleft : ζ.2-δ < s := by
      have := mul_lt_mul_of_pos_left hmid.2 hτ
      dsimp [s]
      linarith
    have hsright : s+τ*S < ζ.2+δ := by
      have := mul_pos (lt_trans ha.1 hmid.1) hτ
      dsimp [s]
      linarith
    have hKV : K ⊆ V := by
      rintro z ⟨hz,ht⟩
      apply hδV
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt]
      exact ⟨(Metric.mem_closedBall.mp (Metric.closure_ball_subset_closedBall hz)).trans_lt hrspace,
        by constructor <;> linarith [ht.1, ht.2]⟩
    have hQV : spaceTimeCylinder (Metric.ball ζ.1 (16*r)) s (s+τ*S) ⊆ V :=
      (Set.prod_mono subset_closure Ioo_subset_Icc_self).trans hKV
    let V' := spaceTimeCylinder (Metric.ball ζ.1 (2*r)) (s+τ*a) (s+τ*S)
    have hV'V : V' ⊆ V := by
      apply Subset.trans _ hQV
      exact Set.prod_mono (Metric.ball_subset_ball (by linarith))
        (Ioo_subset_Ioo_left (le_add_of_nonneg_right (mul_nonneg hτ.le ha.1.le)))
    refine ⟨V', Metric.isOpen_ball.prod isOpen_Ioo, ⟨Metric.mem_ball_self (by positivity), ?_⟩,
      hV'V.trans hVU, lateral_exterior_step p hreceive hden A hw hzero s r μ hr hrden hμ
        (hKV.trans hVU) (ae_restrict_of_ae_restrict_of_subset hQV hb)⟩
    change s+τ*a < ζ.2 ∧ ζ.2 < s+τ*S
    have hleft := mul_lt_mul_of_pos_left hmid.1 hτ
    have hright := mul_lt_mul_of_pos_left hmid.2 hτ
    dsimp [s]
    constructor <;> linarith
  have hstage (j : ℕ) :
      ∃ V : Set (Space n × ℝ), IsOpen V ∧ ζ ∈ V ∧ V ⊆ U ∧
        ∀ᵐ z ∂volume.restrict V, w z ≤ θ^j*M := by
    induction j with
    | zero =>
        exact ⟨U, hw.1.isOpen, hζ, Subset.rfl, by simpa only [pow_zero, one_mul] using hupper⟩
    | succ j ih =>
        obtain ⟨V, hV, hζV, hVU, hb⟩ := ih
        simpa only [pow_succ, mul_assoc, mul_left_comm] using
          hstep hV hζV hVU (mul_pos (pow_pos hθ j) hM) hb
  intro ε hε
  have hlim : Tendsto (fun j : ℕ => θ^j*M) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ.le hθ₁).mul_const M
  obtain ⟨j,hj⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  obtain ⟨V, hV, hζV, hVU, hb⟩ := hstage j
  exact ⟨V, hV, hζV, hVU, hb.mono fun _ hz => hz.trans hj.le⟩

private theorem lateral_of_signed_extensions {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hReceivers : LateralReceivers p) {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ)
    (A : StructureOperator n) [IsPStructure p ν Λ A]
    {D : Set (Space n)} (hD : IsOpen D)
    (hden : ∀ x ∈ frontier D, ∃ β R, 0 < β ∧ β ≤ 1 ∧ 0 < R ∧ ExteriorFractionAt D x β R) {b c : ℝ}
    (u g v : Space n × ℝ → ℝ)
    (hv : ContinuousOn v (spaceTimeCylinder D b c))
    (hvu : v =ᵐ[volume.restrict (spaceTimeCylinder D b c)] u)
    (M : ℝ) (hM : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D b c), |u z| ≤ M)
    (hToUpper : ∀ ζ ∈ frontier D ×ˢ Ioo b c, ∀ δ > 0,
      ∃ V : Set (Space n × ℝ), ζ ∈ V ∧ V ⊆ univ ×ˢ Ioo b c ∧
        ∃ G : Space n × ℝ → HilbertVec n,
          PParabolic.Coefficient.IsWeakSubsolutionWith p A V
            ((Prod.fst ⁻¹' D).indicator (fun z => max (u z-(g ζ+δ)) 0)) G)
    (hToLower : ∀ ζ ∈ frontier D ×ˢ Ioo b c, ∀ δ > 0,
      ∃ V : Set (Space n × ℝ), ζ ∈ V ∧ V ⊆ univ ×ˢ Ioo b c ∧
        ∃ G : Space n × ℝ → HilbertVec n,
          PParabolic.Coefficient.IsWeakSubsolutionWith p A V
            ((Prod.fst ⁻¹' D).indicator (fun z => max (g ζ-δ-u z) 0)) G) :
    ∀ ζ ∈ frontier D ×ˢ Ioo b c,
      Tendsto v (𝓝[spaceTimeCylinder D b c] ζ) (𝓝 (g ζ)) := by
  classical
  intro ζ hζ
  obtain ⟨β, R, hβ, hβ₁, hR, hfrac⟩ := hden ζ.1 hζ.1
  let C := spaceTimeCylinder D b c
  apply tendsto_lateral_of_ae_collars (hD.prod isOpen_Ioo) hv hvu
  intro ε hε
  let δ := ε/2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨V₁, hζ₁, hV₁t, G₁, h₁⟩ := hToUpper ζ hζ δ hδ
  obtain ⟨V₂, hζ₂, hV₂t, G₂, h₂⟩ := hToLower ζ hζ δ hδ
  let w₁ := (Prod.fst ⁻¹' D).indicator (fun z => max (u z-(g ζ+δ)) 0)
  let w₂ := (Prod.fst ⁻¹' D).indicator (fun z => max (g ζ-δ-u z) 0)
  let B := max M 0 + |g ζ| + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hbound (V : Set (Space n × ℝ)) (hVt : V ⊆ univ ×ˢ Ioo b c) :
      ∀ᵐ z ∂volume.restrict V, w₁ z ≤ B ∧ w₂ z ≤ B := by
    have hh := (ae_restrict_iff' (hD.prod isOpen_Ioo).measurableSet).1 hM
    have htime : ∀ᵐ y ∂volume.restrict V, y ∈ univ ×ˢ Ioo b c :=
      ae_restrict_of_ae_restrict_of_subset hVt
        (ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioo))
    filter_upwards [hh.filter_mono (ae_mono Measure.restrict_le_self), htime] with z hz ht
    by_cases hzD : z.1 ∈ D
    · have hbnd := hz ⟨hzD, ht.2⟩
      obtain ⟨hl, hr⟩ := abs_le.mp hbnd
      have hM₀ := le_max_left M 0
      have hg₁ := le_abs_self (g ζ)
      have hg₂ := neg_abs_le (g ζ)
      rw [show w₁ z = max (u z-(g ζ+δ)) 0 by exact indicator_of_mem (show z ∈ Prod.fst ⁻¹' D from hzD) _,
        show w₂ z = max (g ζ-δ-u z) 0 by exact indicator_of_mem (show z ∈ Prod.fst ⁻¹' D from hzD) _]
      dsimp [B]
      exact ⟨max_le (by linarith) hB.le, max_le (by linarith) hB.le⟩
    · simp only [w₁, w₂, indicator_of_notMem (show z ∉ Prod.fst ⁻¹' D from hzD), hB.le, and_self]
  obtain ⟨T₁, hT₁, hζT₁, _hT₁V₁, ht₁⟩ :=
    exterior_vanishing hn p hReceivers hν hΛ hβ hβ₁ hR ζ hfrac A h₁
      (fun z _ hz => indicator_of_notMem (show z ∉ Prod.fst ⁻¹' D from hz) _) hζ₁ B hB ((hbound V₁ hV₁t).mono fun _ hz => hz.1) δ hδ
  obtain ⟨T₂, hT₂, hζT₂, _hT₂V₂, ht₂⟩ :=
    exterior_vanishing hn p hReceivers hν hΛ hβ hβ₁ hR ζ hfrac A h₂
      (fun z _ hz => indicator_of_notMem (show z ∉ Prod.fst ⁻¹' D from hz) _) hζ₂ B hB ((hbound V₂ hV₂t).mono fun _ hz => hz.2) δ hδ
  let T := T₁ ∩ T₂
  refine ⟨T, hT₁.inter hT₂, ⟨hζT₁, hζT₂⟩, ?_⟩
  have hTC₁ : T ∩ C ⊆ T₁ := fun _ hz => hz.1.1
  have hTC₂ : T ∩ C ⊆ T₂ := fun _ hz => hz.1.2
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hTC₁ ht₁,
    ae_restrict_of_ae_restrict_of_subset hTC₂ ht₂,
    ae_restrict_mem ((hT₁.inter hT₂).inter (hD.prod isOpen_Ioo)).measurableSet] with z h1 h2 hz
  have h1' : u z-(g ζ+δ) ≤ δ := (le_max_left _ _).trans (by simpa only [w₁, indicator_of_mem (show z ∈ Prod.fst ⁻¹' D from hz.2.1)] using h1)
  have h2' : g ζ-δ-u z ≤ δ := (le_max_left _ _).trans (by simpa only [w₂, indicator_of_mem (show z ∈ Prod.fst ⁻¹' D from hz.2.1)] using h2)
  dsimp [δ] at h1' h2'
  exact abs_le.mpr ⟨by linarith, by linarith⟩


section SignedTruncation

open FunctionSpaces (spatialMeasure ValueLp DirichletSpace smoothSpatialGradient)
open FunctionSpaces.Evolution (Time HPath ClosedTime timeMeasure DirichletDual)
open FunctionSpaces.Internal (basisVec sourceMixedInclusion sourceMixedAdjoint)
open Equation.LocalEnergy.Weak (HasEnergyOn cylinderMeasure testSpatialGradient testTimeDerivative
  smoothSpatialGradient_slice_eq_testSpatialGradient)
open Equation.Internal.LocalEnergy.Weak (memLp_testTimeDerivative exists_enclosing_subcylinder memLp_timeMeasure_iff ae_timeMeasure_iff)
open Equation.Internal.LocalEnergy.Weak.Trace
open Equation.Internal.LocalEnergy.Weak.Renormalized (memLp_testSpatialGradient_C1)
open Equation.Internal.Reception.TimeTranslation (shiftTime unshiftTime map_shiftTime continuous_shiftTime)
open Dirichlet.Internal.Resolutivity.Dirichlet
  (boundary_zeroExtension_measurable source_cutoff_global_profile_original cutoff_profile_local_energy
    source_weighted_entropy_time_chain entropySlope entropy_action_integral_tendsto
    integrable_dual_profile_test original_lift_graph_weak_time_derivative source_graph_dual_ae_of_generator_tests)
open Existence.Internal.Resolutivity.Dirichlet (HasDD2GraphDerivative orderedLift_hpath_and_timeDerivative)
open Existence.Internal.Replacement (hasDerivAt_compact_smooth_pairing)
private theorem cylinder_measure_eq_restrict {n : ℕ} (D : Set (Space n)) (a b : ℝ) :
    cylinderMeasure D a b = volume.restrict (spaceTimeCylinder D a b) :=
  Measure.prod_restrict _ _

-- Elaborate the generated SizeOf instance separately from the structure.
set_option genSizeOf false in
/-- Raw values, their coherent gradient, and the mixed energy trajectory on a physical slab. -/
private structure LateralEnergySlab {n : ℕ} (p : Exponent) {D : Set (Space n)} (hD : IsOpen D) (b c : ℝ) where
  value : Space n × ℝ → ℝ
  gradient : Space n × ℝ → HilbertVec n
  path : HPath D b c
  profile : Time b c → MixedGraph p hD
  derivative : Time b c → StrongDual ℝ (MixedGraph p hD)
  profile_memLp : MemLp profile p.q (timeMeasure b c)
  derivative_memLp : MemLp derivative p.dual.q (timeMeasure b c)
  energy : HasEnergyOn p D b c value gradient
  derivative_eq : HasDD2GraphDerivative p hD path derivative
  profile_eq : ∀ᵐ t ∂timeMeasure b c, sourceMixedInclusion p hD (profile t) = path.interior t
  value_eq : ∀ᵐ t ∂timeMeasure b c,
    (fun x => value (x,t.val)) =ᵐ[spatialMeasure D] (path.interior t : Space n → ℝ)
  gradient_eq : ∀ᵐ t ∂timeMeasure b c,
    (fun x => gradient (x,t.val)) =ᵐ[spatialMeasure D]
      ((profile t).val.fst.val.snd : Space n → HilbertVec n)

deriving instance SizeOf for LateralEnergySlab

/-- A countable compact exhaustion makes the local slice identities simultaneous
before taking an arbitrary spatial test. -/
private theorem full_energy_of_local_and_memLp {n : ℕ} {p : Exponent}
    {E : Set (Space n)} {a b : ℝ} (hE : IsOpen E) (hab : a < b)
    {q : Space n × ℝ → ℝ} {Gq : Space n × ℝ → HilbertVec n}
    (h : Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (spaceTimeCylinder E a b) q Gq)
    (hq : MemLp q p.q (cylinderMeasure E a b)) (hGq : MemLp Gq p.q (cylinderMeasure E a b)) :
    HasEnergyOn p E a b q Gq := by
  let L := spaceTimeCylinder E a b
  let : LocallyCompactSpace L := (hE.prod isOpen_Ioo).locallyCompactSpace
  let K := CompactExhaustion.choice L
  let S (j : ℕ) := (Subtype.val : L → Space n × ℝ) '' K j
  have hc (j : ℕ) : IsCompact (S j) := (K.isCompact j).image continuous_subtype_val
  have hs (j : ℕ) : S j ⊆ L := by
    rintro z ⟨x, _, rfl⟩
    exact x.property
  choose D hD hcD hDE a' b' haa' ha'b' hb'b hSD using
    fun j => exists_enclosing_subcylinder hE hab (hc j) (hs j)
  have he (j : ℕ) : HasEnergyOn p (D j) (a' j) (b' j) q Gq :=
    h.2.2 _ (hD j) (hcD j) _ _ (ha'b' j) fun _ hz =>
      ⟨hDE j hz.1, (haa' j).trans_le hz.2.1, hz.2.2.trans_lt (hb'b j)⟩
  have hae (j : ℕ) : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ioo (a' j) (b' j) →
      FunctionSpaces.HasWeakGradientOn (D j) (fun x => q (x,t)) (fun x i => Gq (x,t) i) :=
    (ae_restrict_iff' measurableSet_Ioo).mp (he j).weakGradient
  refine ⟨hq, hGq, (ae_restrict_iff' measurableSet_Ioo).mpr ?_⟩
  filter_upwards [ae_all_iff.mpr hae] with t ht htI i φ hφ hcφ hsφ
  by_cases hempty : (tsupport φ).Nonempty
  · have hprod : tsupport φ ×ˢ ({t} : Set ℝ) ⊆ L := by
      intro z hz
      have hzt : z.2 = t := hz.2
      exact ⟨hsφ hz.1, hzt.symm ▸ htI⟩
    have hcomp : IsCompact ((Subtype.val : L → Space n × ℝ) ⁻¹' (tsupport φ ×ˢ {t})) :=
      by
        rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, image_preimage_eq_of_subset]
        · exact hcφ.isCompact.prod isCompact_singleton
        · simpa only [Subtype.range_coe] using hprod
    obtain ⟨j, hj⟩ := K.exists_superset_of_isCompact hcomp
    have hinside : tsupport φ ×ˢ ({t} : Set ℝ) ⊆ spaceTimeCylinder (D j) (a' j) (b' j) :=
      fun z hz => hSD j ⟨⟨z, hprod hz⟩, hj hz, rfl⟩
    obtain ⟨x, hx⟩ := hempty
    have hxt : (x,t) ∈ tsupport φ ×ˢ ({t} : Set ℝ) := ⟨hx, mem_singleton t⟩
    have htj : t ∈ Ioo (a' j) (b' j) := (hinside hxt).2
    have hφD : tsupport φ ⊆ D j := by
      intro y hy
      have hyt : (y,t) ∈ tsupport φ ×ˢ ({t} : Set ℝ) := ⟨hy, mem_singleton t⟩
      exact (hinside hyt).1
    have eq1 (U : Set (Space n)) (hsub : tsupport φ ⊆ U) :
        (∫ y in U, q (y,t) * fderiv ℝ φ y (FunctionSpaces.Internal.basisVec i)) =
          ∫ y, q (y,t) * fderiv ℝ φ y (FunctionSpaces.Internal.basisVec i) := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      rw [fderiv_of_notMem_tsupport ℝ (fun hy' => hy (hsub hy')), zero_apply, mul_zero]
    have eq2 (U : Set (Space n)) (hsub : tsupport φ ⊆ U) :
        (∫ y in U, Gq (y,t) i * φ y) = ∫ y, Gq (y,t) i * φ y := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      rw [image_eq_zero_of_notMem_tsupport (fun hy' => hy (hsub hy')), mul_zero]
    rw [eq1 _ hsφ, eq2 _ hsφ, ← eq1 _ hφD, ← eq2 _ hφD]
    exact ht j htj i φ hφ hcφ hφD
  · have hzero : φ = 0 := by
      funext y
      exact image_eq_zero_of_notMem_tsupport (fun hy => hempty ⟨y, hy⟩)
    simp [hzero]

/-- Integration by parts for the scalar pairing of the smooth lift against a fixed pivot test. -/
private theorem lift_pairing_ibp {n : ℕ} {D : Set (Space n)} {a c : ℝ}
    (hDb : Bornology.IsBounded D)
    {F : Space n × ℝ → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hcF : HasCompactSupport F)
    (v : ValueLp D) {η : ℝ → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hcη : HasCompactSupport η) (hsη : tsupport η ⊆ Ioo a c) :
    (∫ t : Time a c, (∫ x, F (x,t.val) * v x ∂spatialMeasure D) * deriv η t.val
      ∂timeMeasure a c) =
      -(∫ t : Time a c, (∫ x, testTimeDerivative F (x,t.val) * v x ∂spatialMeasure D) *
        η t.val ∂timeMeasure a c) := by
  let J (t : ℝ) := ∫ x, F (x,t) * v x ∂spatialMeasure D
  let K (t : ℝ) := ∫ x, testTimeDerivative F (x,t) * v x ∂spatialMeasure D
  obtain ⟨hK, hJK⟩ := hasDerivAt_compact_smooth_pairing hDb F hF hcF v
  change Continuous K at hK
  change ∀ t, HasDerivAt J (K t) t at hJK
  have hJ : Continuous J := continuous_iff_continuousAt.mpr fun t => (hJK t).continuousAt
  have hparts := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := J) (u' := K) (v := η) (v' := deriv η)
    (fun t _ => hJK t) (fun t _ => (hη.differentiable (by norm_num) t).hasDerivAt)
    ((hJ.mul (hη.continuous_deriv (by norm_num))).integrable_of_hasCompactSupport hcη.deriv.mul_left)
    ((hK.mul hη.continuous).integrable_of_hasCompactSupport hcη.mul_left)
    ((hJ.mul hη.continuous).integrable_of_hasCompactSupport hcη.mul_left)
  change (∫ t : Time a c, J t.val * deriv η t.val ∂timeMeasure a c) =
    -(∫ t : Time a c, K t.val * η t.val ∂timeMeasure a c)
  rw [FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp (b := a) (T := c)
      (fun t => J t * deriv η t),
    FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp (b := a) (T := c)
      (fun t => K t * η t)]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo a c)
      (f := fun t => J t * deriv η t)
      (fun t ht => by rw [deriv_of_notMem_tsupport (fun hh => ht (hsη hh)), mul_zero]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo a c)
      (f := fun t => K t * η t)
      (fun t ht => by rw [image_eq_zero_of_notMem_tsupport (fun hh => ht (hsη hh)), mul_zero])]
  exact hparts

/-- Identify the supplied increment path with the actual coefficient-flux derivative. -/
private theorem dirichlet_increment_derivative {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsEnergyExponent n p) {ν Λ : ℝ} (A : StructureOperator n)
    [IsPStructure p ν Λ A]
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) {a c : ℝ}
    {u F : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hcF : HasCompactSupport F)
    (hG : MemLp G p.q (cylinderMeasure D a c))
    (hu : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D a c) u G)
    (P : HPath D a c)
    (hP : ∀ t : ClosedTime a c, PParabolic.Coefficient.IsIdentifiedSlice (u - F) P t) :
    ∃ d : Time a c → DirichletDual hn p hD hDb, MemLp d p.dual.q (timeMeasure a c) ∧
      FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p hD hDb
        ((isEnergyExponent_iff n p).mp hp) P d ∧
      ∀ᵐ t ∂timeMeasure a c, ∀ v : DirichletSpace hn p hD hDb,
        d t v = (∫ x, -testTimeDerivative F (x,t.val) * v.scalarLp x ∂spatialMeasure D) -
          (∫ x, inner ℝ (A (x,t.val) (G (x,t.val))) (v.gradientLp x) ∂spatialMeasure D) := by
  let : IsFiniteMeasureOnCompacts (cylinderMeasure D a c) :=
    (cylinder_measure_eq_restrict D a c).symm ▸ inferInstanceAs
      (IsFiniteMeasureOnCompacts (volume.restrict (spaceTimeCylinder D a c)))
  have hflux := Coefficient.Internal.memLp_flux_on_cylinder p (ν := ν) (Λ := Λ) A hG
  have hFtime := (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative
    hF hcF p.dual.q (cylinderMeasure D a c)).neg
  have hzero : MemLp (0 : Space n × ℝ → ℝ) p.dual.q (cylinderMeasure D a c) := MemLp.zero
  obtain ⟨e, he, heraw⟩ := PParabolic.Coefficient.exists_source_flux_dual
    (hn := hn) (ho := hD) (hb := hDb) hflux hzero
  obtain ⟨d, hd, hdraw⟩ := PParabolic.Coefficient.exists_source_flux_dual
    (hn := hn) (ho := hD) (hb := hDb) hflux hFtime
  refine ⟨d, hd, ?_, hdraw⟩
  let hp' := (isEnergyExponent_iff n p).mp hp
  apply weakIdentity_of_supportedSmooth hp' (P.memLp_interior ∞) hd
  intro ψ hψ hcψ hsψ η hη hcη hsη
  let v := DirichletSpace.ofSupportedSmooth
    (hn := hn) (p := p) (ho := hD) (hb := hDb) ψ hψ hcψ hsψ
  let V := FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp' v
  have hval : (v.scalarLp : Space n → ℝ) =ᵐ[spatialMeasure D] ψ :=
    ofSupportedSmooth_scalar_ae ψ hψ hcψ hsψ
  have hg : (v.gradientLp : Space n → HilbertVec n) =ᵐ[spatialMeasure D]
      FunctionSpaces.smoothSpatialGradient ψ :=
    ofSupportedSmooth_gradient_ae ψ hψ hcψ hsψ
  have hV : (V : Space n → ℝ) =ᵐ[spatialMeasure D] ψ :=
    (DirichletSpace.toValueLp_ae hp' v).trans hval
  have hU :
      (∫ t : Time a c, (∫ x, u (x,t.val) * ψ x ∂spatialMeasure D) * deriv η t.val
        ∂timeMeasure a c) = -(∫ t, e t v * η t.val ∂timeMeasure a c) := by
    rw [hu.integral_tensor_identity (ν := ν) (Λ := Λ) ψ hψ hcψ hsψ η hη hcη hsη]
    congr 1
    apply integral_congr_ae
    filter_upwards [heraw] with t ht
    rw [ht v, integral_congr_ae (hg.mono fun x hx =>
      congrArg (inner ℝ (A (x,t.val) (G (x,t.val)))) hx)]
    simp
  have hL :
      (∫ t : Time a c, inner ℝ (P.interior t) V * deriv η t.val +
        ((∫ x, F (x,t.val) * V x ∂spatialMeasure D) * deriv η t.val)
        ∂timeMeasure a c) =
      ∫ t : Time a c, (∫ x, u (x,t.val) * ψ x ∂spatialMeasure D) * deriv η t.val
        ∂timeMeasure a c := by
    apply integral_congr_ae
    filter_upwards with t
    rw [← add_mul, L2.inner_def, ← integral_add]
    · congr 1
      apply integral_congr_ae
      filter_upwards [hP (Time.toClosed t), hV] with x hx hVx
      change u (x,t.val) - F (x,t.val) = P.interior t x at hx
      simp only [← hx, hVx, Real.inner_apply]
      ring
    · exact L2.integrable_inner _ _
    · let : IsFiniteMeasure (spatialMeasure D) :=
        isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
      obtain ⟨C, hC⟩ := hF.continuous.bounded_above_of_compact_support hcF
      have hFs : MemLp (fun x => F (x,t.val)) 2 (spatialMeasure D) :=
        MemLp.of_bound
          ((hF.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
          C (Eventually.of_forall fun x => hC (x,t.val))
      exact hFs.integrable_mul (Lp.memLp V)
  have hR :
      (∫ t : Time a c, d t v * η t.val ∂timeMeasure a c) =
        ∫ t : Time a c, e t v * η t.val -
          ((∫ x, testTimeDerivative F (x,t.val) * V x ∂spatialMeasure D) * η t.val)
          ∂timeMeasure a c := by
    apply integral_congr_ae
    filter_upwards [hdraw, heraw] with t ht he'
    rw [ht v, he' v]
    simp only [Pi.neg_apply, Pi.zero_apply, zero_mul, integral_zero]
    have hsign : (∫ x, -testTimeDerivative F (x,t.val) * v.scalarLp x ∂spatialMeasure D) =
        -(∫ x, testTimeDerivative F (x,t.val) * V x ∂spatialMeasure D) := by
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards [hval.trans hV.symm] with x hx
      rw [hx, neg_mul]
    rw [hsign]
    ring
  change (∫ t : Time a c, inner ℝ (P.interior t) V * deriv η t.val ∂timeMeasure a c) =
    -(∫ t : Time a c, d t v * η t.val ∂timeMeasure a c)
  have hPi : Integrable (fun t : Time a c => inner ℝ (P.interior t) V * deriv η t.val)
      (timeMeasure a c) := by
    have hPi : MemLp (fun t : Time a c => inner ℝ (P.interior t) V) ∞ (timeMeasure a c) := by
      simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm] using
        (innerSL ℝ V).comp_memLp' (P.memLp_interior ∞)
    exact ((hPi.integrable le_top).mul_of_top_right
      (FunctionSpaces.Internal.Evolution.memLp_time_restriction
        (hη.continuous_deriv (by norm_num)) ∞)).congr
          (Eventually.of_forall fun t => mul_comm (deriv η t.val) (inner ℝ (P.interior t) V))
  have hFi : Integrable (fun t : Time a c =>
      (∫ x, F (x,t.val) * V x ∂spatialMeasure D) * deriv η t.val) (timeMeasure a c) := by
    obtain ⟨_, hder⟩ := hasDerivAt_compact_smooth_pairing hDb F hF hcF V
    have hcont : Continuous (fun t : ℝ => ∫ x, F (x,t) * V x ∂spatialMeasure D) :=
      continuous_iff_continuousAt.mpr fun x => (hder x).continuousAt
    exact (FunctionSpaces.Internal.Evolution.memLp_time_restriction
      (hcont.mul (hη.continuous_deriv (by norm_num))) ∞).integrable le_top
  have hei : Integrable (fun t : Time a c => e t v * η t.val) (timeMeasure a c) := by
    have hev : Integrable (fun t => e t v) (timeMeasure a c) :=
      ((ContinuousLinearMap.apply ℝ ℝ v).comp_memLp' he).integrable p.dual.q_one_lt.le
    exact (hev.mul_of_top_right
      (FunctionSpaces.Internal.Evolution.memLp_time_restriction hη.continuous ∞)).congr
        (Eventually.of_forall fun t => mul_comm (η t.val) (e t v))
  have hKi : Integrable (fun t : Time a c =>
      (∫ x, testTimeDerivative F (x,t.val) * V x ∂spatialMeasure D) * η t.val) (timeMeasure a c) := by
    have hcont : Continuous (fun t : ℝ =>
        ∫ x, testTimeDerivative F (x,t) * V x ∂spatialMeasure D) :=
      (hasDerivAt_compact_smooth_pairing hDb F hF hcF V).1
    exact (FunctionSpaces.Internal.Evolution.memLp_time_restriction
      (hcont.mul hη.continuous) ∞).integrable le_top
  rw [integral_add hPi hFi, hU] at hL
  rw [hR, integral_sub hei hKi]
  linarith only [hL, lift_pairing_ibp hDb hF hcF V hη hcη hsη]

/-- The actual smooth lift and zero-lateral profile give full-cylinder value and gradient energy. -/
private theorem dirichlet_full_energy {n : ℕ} (p : Exponent)
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) {a c : ℝ} (hac : a < c)
    {u F : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hcF : HasCompactSupport F)
    (hu : Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p
      (spaceTimeCylinder D a c) u G)
    (hzero : HasZeroLateralProfileOn p hD (Ioo a c) (u - F) (G - testSpatialGradient F)) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a c u G := by
  obtain ⟨z, hz, hzrep⟩ := hzero
  let Lv : SobolevZero p hD →L[ℝ] Lp ℝ p.q (spatialMeasure D) :=
    (WithLp.fstL p.q ℝ _ _).comp (FunctionSpaces.zeroTraceGraph p hD).subtypeL
  let Lg : SobolevZero p hD →L[ℝ] Lp (HilbertVec n) p.q (spatialMeasure D) :=
    (WithLp.sndL p.q ℝ _ _).comp (FunctionSpaces.zeroTraceGraph p hD).subtypeL
  let : IsFiniteMeasure (spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasureOnCompacts (cylinderMeasure D a c) :=
    (cylinder_measure_eq_restrict D a c).symm ▸ inferInstanceAs
      (IsFiniteMeasureOnCompacts (volume.restrict (spaceTimeCylinder D a c)))
  have hFmem : MemLp F p.q (cylinderMeasure D a c) :=
    hF.continuous.memLp_of_hasCompactSupport hcF
  have hFG : MemLp (testSpatialGradient F) p.q (cylinderMeasure D a c) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient hF hcF _
      (cylinderMeasure D a c)
  have hu₀ : AEStronglyMeasurable u (cylinderMeasure D a c) :=
    (cylinder_measure_eq_restrict D a c).symm ▸ hu.1
  have hG₀ : AEStronglyMeasurable G (cylinderMeasure D a c) :=
    (cylinder_measure_eq_restrict D a c).symm ▸ hu.2.1
  have hvLp : MemLp (u - F) p.q (cylinderMeasure D a c) := by
    have hm := hu₀.sub hFmem.aestronglyMeasurable
    have heq := PParabolic.Analysis.Internal.eLpNorm_prod_eq_of_Lp_sections
      p.q_lt_top.ne hm (fun t => Lv (z t)) (hzrep.mono fun _ ht => ht.1)
    exact (memLp_iff_eLpNorm_of_ne_zero p.q_ne_zero).2
      (heq ▸ (Lv.comp_memLp' hz).eLpNorm_lt_top)
  have hgvLp : MemLp (G - testSpatialGradient F) p.q (cylinderMeasure D a c) := by
    have hm := hG₀.sub hFG.aestronglyMeasurable
    have heq := PParabolic.Analysis.Internal.eLpNorm_prod_eq_of_Lp_sections
      p.q_lt_top.ne hm (fun t => Lg (z t)) (hzrep.mono fun _ ht => ht.2)
    exact (memLp_iff_eLpNorm_of_ne_zero p.q_ne_zero).2
      (heq ▸ (Lg.comp_memLp' hz).eLpNorm_lt_top)
  exact full_energy_of_local_and_memLp hD hac hu
    (by simpa only [sub_add_cancel] using hvLp.add hFmem)
    (by simpa only [sub_add_cancel] using hgvLp.add hFG)

public theorem _root_.PParabolic.Coefficient.Internal.lateral_dirichlet_fullEnergy
    {n : ℕ} (p : Exponent)
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) {a c : ℝ} (hac : a < c)
    {u F : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hcF : HasCompactSupport F)
    (hu : Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p
      (spaceTimeCylinder D a c) u G)
    (hzero : HasZeroLateralProfileOn p hD (Ioo a c) (u - F) (G - testSpatialGradient F)) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a c u G :=
  dirichlet_full_energy p hD hDb hac hF hcF hu hzero

set_option maxHeartbeats 700000 in
/-- Realize a space-time flux as a dual functional on the mixed tests. -/
private theorem exists_mixed_flux_dual {n : ℕ} (p : Exponent)
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {b c : ℝ} (Jraw : Space n × Time b c → HilbertVec n)
    (hFjoint : MemLp Jraw p.dual.q (FunctionSpaces.Evolution.spaceTimeMeasure D b c)) :
    ∃ d : Time b c → StrongDual ℝ (MixedGraph p hD),
      MemLp d p.dual.q (timeMeasure b c) ∧
      ∀ᵐ t ∂timeMeasure b c, ∀ w : MixedGraph p hD,
        d t w = -(∫ x, inner ℝ (Jraw (x,t)) (w.val.fst.val.snd x) ∂spatialMeasure D) := by
  let μ := timeMeasure b c
  let μx := spatialMeasure D
  let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let J := hFjoint.toLp Jraw
  let hsliceData :=
    FunctionSpaces.Internal.Evolution.exists_spaceTimeLp_equiv_iteratedLp (D := D) hDb b c (E := HilbertVec n) p.dual
  let toSlices := Classical.choose hsliceData
  have hSlices := (Classical.choose_spec hsliceData).1
  let H : Time b c → Lp (HilbertVec n) p.dual.q μx := toSlices J
  have hH : MemLp H p.dual.q μ := Lp.memLp (toSlices J)
  obtain ⟨d,hd,hda⟩ :=
    PParabolic.FunctionSpaces.Internal.Resolutivity.Dirichlet.exists_source_graph_flux_dual p hD H hH
  have hJraw : ∀ᵐ t ∂μ, ∀ᵐ x ∂μx, J (x,t) = Jraw (x,t) :=
    FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_spatial_sections hFjoint.coeFn_toLp
  refine ⟨d, hd, ?_⟩
  filter_upwards [hSlices J, hJraw] with t ht htJ w
  rw [hda]
  apply congrArg Neg.neg
  apply integral_congr_ae
  filter_upwards [ht,htJ] with x hx hxJ
  exact congrArg (fun Jx : HilbertVec n => inner ℝ Jx (w.val.fst.val.snd x)) (hx.trans hxJ)

open Equation.LocalEnergy.Weak (HasEnergyOn testSpatialGradient
  smoothSpatialGradient_slice_eq_testSpatialGradient)
open FunctionSpaces.Evolution (initialTime)

set_option maxHeartbeats 500000 in
/-- Identify the mixed derivative of a homogeneous solution with its negative flux. -/
private theorem structural_solution_mixed_balance {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    {ν Λ : ℝ} (A : StructureOperator n) [IsPStructure p ν Λ A]
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) {b c : ℝ}
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (hu : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D b c) u G)
    (hG : MemLp G p.q (cylinderMeasure D b c))
    (P : HPath D b c) (E : Time b c → StrongDual ℝ (MixedGraph p hD))
    (he : MemLp E p.dual.q (timeMeasure b c))
    (hd : HasDD2GraphDerivative p hD P E)
    (hP : ∀ᵐ t ∂timeMeasure b c, (fun x => u (x,t.val)) =ᵐ[spatialMeasure D] P.interior t) :
    ∀ᵐ t ∂timeMeasure b c, ∀ w : MixedGraph p hD,
      Integrable (fun x => inner ℝ (A (x,t.val) (G (x,t.val))) (w.val.fst.val.snd x))
        (spatialMeasure D) ∧
      E t w = -(∫ x, inner ℝ (A (x,t.val) (G (x,t.val))) (w.val.fst.val.snd x)
        ∂spatialMeasure D) := by
  let μ := timeMeasure b c
  let μx := spatialMeasure D
  let J : Space n × ℝ → HilbertVec n := fun z => A z (G z)
  have hJ : MemLp J p.dual.q (cylinderMeasure D b c) :=
    Coefficient.Internal.memLp_flux_on_cylinder p (ν := ν) (Λ := Λ) A hG
  let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo b c)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hsec : ∀ᵐ t ∂μ, MemLp (fun x => J (x,t.val)) p.dual.q μx :=
    ae_timeMeasure_iff.mpr (Analysis.Internal.ae_memLp_sections p.dual hJ)
  let Jt : Space n × Time b c → HilbertVec n := fun z => J (z.1,z.2.val)
  have hJt : MemLp Jt p.dual.q (FunctionSpaces.Evolution.spaceTimeMeasure D b c) :=
    Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mpr hJ
  obtain ⟨q, hq, hqval⟩ := exists_mixed_flux_dual p hD hDb Jt hJt
  have heq : E =ᵐ[μ] q := by
    apply source_graph_dual_ae_of_generator_tests hn p hD E q
      (he.integrable p.dual.q_one_lt.le) (hq.integrable p.dual.q_one_lt.le)
    intro ψ hψ hcψ hsψ _ θ hθ hcθ hsθ
    let ψgraph := Comparison.Internal.supportedSmoothMixedGraph p hD ψ hψ hcψ hsψ
    let v : MixedGraph p hD := ⟨WithLp.toLp 1 ψgraph.val, ψgraph.property⟩
    change (∫ t, θ t.val * E t v ∂μ) = ∫ t, θ t.val * q t v ∂μ
    have hψ₂ : MemLp ψ 2 μx := (hψ.continuous.memLp_of_hasCompactSupport hcψ).restrict D
    have hv : (sourceMixedInclusion p hD v : Space n → ℝ) =ᵐ[μx] ψ := hψ₂.coeFn_toLp
    have hgrad : (v.val.fst.val.snd : Space n → HilbertVec n) =ᵐ[μx] smoothSpatialGradient ψ :=
      (FunctionSpaces.Internal.memLp_smoothSpatialGradient p hψ hcψ).coeFn_toLp
    let m (t : Time b c) : ℝ := ∫ x, u (x,t.val) * ψ x ∂μx
    let f (t : Time b c) : ℝ := ∫ x, inner ℝ (J (x,t.val)) (smoothSpatialGradient ψ x) ∂μx
    have hinner : ∀ᵐ t ∂μ, inner ℝ (P.interior t) (sourceMixedInclusion p hD v) = m t := by
      filter_upwards [hP] with t ht
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [ht, hv] with x hx hψx
      change ((sourceMixedInclusion p hD v) x) * P.interior t x = _
      rw [← hx, hψx, mul_comm]
    have hleft : (∫ t, inner ℝ (P.interior t) (sourceMixedInclusion p hD v) *
        deriv θ t.val ∂μ) = ∫ t, m t * deriv θ t.val ∂μ :=
      integral_congr_ae (hinner.mono fun t ht => congrArg (· * deriv θ t.val) ht)
    have hright : (∫ t, θ t.val * q t v ∂μ) = -(∫ t, f t * θ t.val ∂μ) := by
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards [hqval] with t ht
      rw [ht]
      have h := integral_congr_ae (hgrad.mono fun x hx =>
        congrArg (inner ℝ (J (x,t.val))) hx)
      change θ t.val * -(∫ x, inner ℝ (J (x,t.val)) (v.val.fst.val.snd x) ∂μx) = _
      rw [h]
      change θ t.val * -(f t) = -(f t * θ t.val)
      ring
    have hweak := hd.test v θ hθ hcθ hsθ
    rw [hleft] at hweak
    have htensor := hu.integral_tensor_identity (ν := ν) (Λ := Λ) ψ hψ hcψ hsψ θ hθ hcθ hsθ
    have htest : (∫ t, m t * deriv θ t.val ∂μ) = ∫ t, f t * θ t.val ∂μ := by
      simpa only [m, f, J, μ, μx, Pi.zero_apply, zero_mul, integral_zero, zero_sub, neg_mul,
        integral_neg, neg_neg] using htensor
    calc
      _ = ∫ t, E t v * θ t.val ∂μ :=
        integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)
      _ = -(∫ t, m t * deriv θ t.val ∂μ) := neg_eq_iff_eq_neg.mp hweak.symm
      _ = -(∫ t, f t * θ t.val ∂μ) := congrArg Neg.neg htest
      _ = _ := hright.symm
  filter_upwards [heq, hqval, hsec] with t ht htv htJ w
  refine ⟨Analysis.Internal.integrable_dual_inner p htJ (Lp.memLp w.val.fst.val.snd), ?_⟩
  exact (congrArg (fun e : StrongDual ℝ (MixedGraph p hD) => e w) ht).trans (htv w)

/-- Raw energy of a globally smooth lift on the bounded closed slab. -/
private theorem smooth_dirichlet_lift_energy {n : ℕ} (p : Exponent)
    {D : Set (Space n)} (hD : IsOpen D) (hDc : IsCompact (closure D)) {b c : ℝ}
    (g : Space n × ℝ → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    HasEnergyOn p D b c g (testSpatialGradient g) := by
  have hK : IsCompact (closure D ×ˢ Icc b c) := hDc.prod isCompact_Icc
  have hsub : spaceTimeCylinder D b c ⊆ closure D ×ˢ Icc b c :=
    prod_mono subset_closure Ioo_subset_Icc_self
  have hμ : cylinderMeasure D b c =
      (volume : Measure (Space n × ℝ)).restrict (spaceTimeCylinder D b c) :=
    Measure.prod_restrict D (Ioo b c)
  have hm (f : Space n × ℝ → ℝ) (hf : Continuous f) :
      MemLp f p.q (volume.restrict (spaceTimeCylinder D b c)) := by
    let : IsFiniteMeasure (volume.restrict (spaceTimeCylinder D b c)) :=
      isFiniteMeasure_restrict.mpr ((measure_mono hsub).trans_lt hK.measure_lt_top).ne
    obtain ⟨C, hC⟩ := hK.bddAbove_image hf.norm.continuousOn
    apply MemLp.of_bound hf.aestronglyMeasurable C
    filter_upwards [ae_restrict_mem (hD.prod isOpen_Ioo).measurableSet] with z hz
    exact hC ⟨z, hsub hz, rfl⟩
  have hg' := Equation.Internal.LocalEnergy.Weak.Renormalized.continuous_testSpatialGradient_C1
    (hg.of_le (by norm_num))
  have hmG : MemLp (testSpatialGradient g) p.q (volume.restrict (spaceTimeCylinder D b c)) := by
    have h₀ := hm (fun z => ‖testSpatialGradient g z‖) hg'.norm
    exact (memLp_norm_iff hg'.aestronglyMeasurable).mp h₀
  refine ⟨hμ.symm ▸ hm g hg.continuous, hμ.symm ▸ hmG, ?_⟩
  filter_upwards with t
  have hc : ContDiff ℝ (⊤ : ℕ∞) (fun x : Space n => g (x,t)) :=
    hg.comp (contDiff_id.prodMk contDiff_const)
  have h := FunctionSpaces.Internal.BoundaryTrace.hasWeakGradientOn_globalSmooth (D := D) hc
  have hgrad : (fun x i => fderiv ℝ (fun y : Space n => g (y,t)) x (basisVec i)) =
      (fun x i => testSpatialGradient g (x,t) i) := by
    funext x i
    exact congrArg (fun v : HilbertVec n => v i)
      (smoothSpatialGradient_slice_eq_testSpatialGradient (hg.differentiable (by simp)) x t)
  exact hgrad ▸ h

set_option maxHeartbeats 450000 in
/-- Addition of mixed derivatives on the same closed pivot slab. -/
private theorem mixed_graph_derivative_add {n : ℕ} (p : Exponent)
    {D : Set (Space n)} (hD : IsOpen D) {b c : ℝ}
    (U V : HPath D b c) (d e : Time b c → StrongDual ℝ (MixedGraph p hD))
    (hd : MemLp d p.dual.q (timeMeasure b c))
    (he : MemLp e p.dual.q (timeMeasure b c))
    (hU : HasDD2GraphDerivative p hD U d)
    (hV : HasDD2GraphDerivative p hD V e) :
    HasDD2GraphDerivative p hD (U + V) (d + e) := by
  constructor
  intro v θ hθ hcθ hsθ
  let μ := timeMeasure b c
  let vH : ValueLp D := sourceMixedInclusion p hD v
  let f (W : HPath D b c) (t : Time b c) : ℝ := inner ℝ (W.interior t) vH * deriv θ t.val
  let g (a : Time b c → StrongDual ℝ (MixedGraph p hD)) (t : Time b c) : ℝ := a t v * θ t.val
  have hθmem : MemLp (fun t : Time b c => θ t.val) ∞ μ := memLp_timeMeasure_iff.mpr
    ((hθ.continuous.memLp_of_hasCompactSupport hcθ).restrict _)
  have hdθmem : MemLp (fun t : Time b c => deriv θ t.val) ∞ μ := memLp_timeMeasure_iff.mpr
    (((hθ.continuous_deriv (by norm_num)).memLp_of_hasCompactSupport hcθ.deriv).restrict _)
  have hg (a : Time b c → StrongDual ℝ (MixedGraph p hD)) (ha : MemLp a p.dual.q μ) :
      Integrable (g a) μ :=
    integrable_dual_profile_test μ p.dual.q p.dual.q_one_lt.le a ha v _ hθmem
  have hf (W : HPath D b c) : Integrable (f W) μ := by
    let j : ValueLp D →L[ℝ] ℝ := (innerSL ℝ) vH
    have hj : MemLp (fun t : Time b c => j (W.interior t)) 1 μ :=
      j.comp_memLp' (W.memLp_interior 1)
    apply ((hj.integrable le_rfl).mul_of_top_right hdθmem).congr
    filter_upwards with t
    change deriv θ t.val * inner ℝ vH (W.interior t) = inner ℝ (W.interior t) vH * deriv θ t.val
    rw [real_inner_comm, mul_comm]
  have h₁ : ∫ t, f U t ∂μ = -(∫ t, g d t ∂μ) := hU.test v θ hθ hcθ hsθ
  have h₂ : ∫ t, f V t ∂μ = -(∫ t, g e t ∂μ) := hV.test v θ hθ hcθ hsθ
  have hl : (∫ t, f (U + V) t ∂μ) = ∫ t, f U t + f V t ∂μ :=
    integral_congr_ae (Eventually.of_forall fun t => by
      change inner ℝ (U.interior t + V.interior t) vH * deriv θ t.val = _
      simp only [f, inner_add_left, add_mul])
  have hr : (∫ t, g (d + e) t ∂μ) = ∫ t, g d t + g e t ∂μ :=
    integral_congr_ae (Eventually.of_forall fun t => by
      change (d t + e t) v * θ t.val = _
      simp only [g, add_apply, add_mul])
  change (∫ t, f (U + V) t ∂μ) = -(∫ t, g (d + e) t ∂μ)
  rw [hl, hr, integral_add (hf U) (hf V), integral_add (hg d hd) (hg e he), h₁, h₂]
  exact (neg_add _ _).symm

set_option maxHeartbeats 350000 in
/-- Add the actual smooth lift derivative to the correction derivative. -/
private theorem smooth_dirichlet_derivative_add {n : ℕ} (p : Exponent)
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {b c : ℝ} (F : Existence.Replacement.SmoothLifting D b c)
    (W : LateralEnergySlab p hD b c) (L Ld : HPath D b c)
    (hL : ∀ t : ClosedTime b c, (L t : Space n → ℝ) =ᵐ[spatialMeasure D] fun x => F.toFun (x,t.val))
    (hLd : ∀ t : ClosedTime b c, (Ld t : Space n → ℝ) =ᵐ[spatialMeasure D] fun x =>
      (fderiv ℝ F.toFun (x,t.val)) ((0 : Space n),(1 : ℝ))) :
    let E := W.derivative + (fun t : Time b c => sourceMixedAdjoint p hD (Ld.interior t))
    MemLp E p.dual.q (timeMeasure b c) ∧ HasDD2GraphDerivative p hD (W.path + L) E := by
  let l := fun t : Time b c => sourceMixedAdjoint p hD (Ld.interior t)
  have hl : MemLp l p.dual.q (timeMeasure b c) :=
    (sourceMixedAdjoint p hD).comp_memLp' (Ld.memLp_interior p.dual.q)
  have hLder : HasDD2GraphDerivative p hD L l := by
    constructor
    intro v θ hθ hcθ hsθ
    have h := original_lift_graph_weak_time_derivative p hD hDb F L Ld hL hLd v θ hθ hcθ hsθ
    exact neg_eq_iff_eq_neg.mp h.symm
  have he : MemLp (W.derivative + l) p.dual.q (timeMeasure b c) :=
    (Dirichlet.Internal.Resolutivity.Dirichlet.memLp_dual_add_integrable
      (timeMeasure b c) p.dual.q p.dual.q_one_lt.le W.derivative l W.derivative_memLp hl).1
  have hadd := mixed_graph_derivative_add (b := b) (c := c) p hD W.path L W.derivative l
    W.derivative_memLp hl W.derivative_eq hLder
  change MemLp (W.derivative + l) p.dual.q (timeMeasure b c) ∧
    HasDD2GraphDerivative p hD (W.path + L) (W.derivative + l)
  exact ⟨he, hadd⟩

/-- The signed extension's raw gradient is available from the mixed slab before deriving its
weak differential inequality. -/
private theorem correction_slab_lateral_truncation_energy {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    {ν Λ : ℝ} (A : StructureOperator n) [IsPStructure p ν Λ A]
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {b c : ℝ} (hbc : b < c)
    (g : Space n × ℝ → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (W : LateralEnergySlab p hD b c)
    (hu : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D b c)
      (g+W.value) (testSpatialGradient g+W.gradient))
    {N Q : Set (Space n × ℝ)} (hN : IsOpen N) (hQ : IsOpen Q)
    (hQc : IsCompact (closure Q)) (hQN : closure Q ⊆ N)
    (hQt : Q ⊆ univ ×ˢ Ioo b c)
    (k : ℝ) (horder : ∀ z ∈ N, z.1 ∈ frontier D → z.2 ∈ Icc b c → g z ≤ k) :
    let u := g+W.value
    let G := testSpatialGradient g+W.gradient
    let v := fun z : Space n × ℝ => D.indicator (fun x => max (u (x,z.2)-k) 0) z.1
    let H := fun z : Space n × ℝ => D.indicator
      (fun x => @ite (HilbertVec n) (k < u (x,z.2)) (Classical.propDecidable _) (G (x,z.2)) 0) z.1
    PParabolic.Coefficient.WeakData p A Q v H 0 := by
  let u := g+W.value
  let G := testSpatialGradient g+W.gradient
  let F : Existence.Replacement.SmoothLifting D b c :=
    ⟨g, univ, isOpen_univ, subset_univ _, hg.contDiffOn⟩
  have huv : ∀ᵐ t ∂timeMeasure b c, ∀ᵐ x ∂spatialMeasure D,
      u (x,t.val) = (W.profile t).val.snd x + F.toFun (x,t.val) := by
    filter_upwards [W.profile_eq, W.value_eq] with t ht ht'
    filter_upwards [ht'] with x hx
    have hprofile : (W.profile t).val.snd = W.path.interior t := ht
    change g (x,t.val) + W.value (x,t.val) = (W.profile t).val.snd x + g (x,t.val)
    rw [hprofile, hx, add_comm]
  have hug : ∀ᵐ t ∂timeMeasure b c, ∀ᵐ x ∂spatialMeasure D, ∀ i : Fin n,
      G (x,t.val) i = (W.profile t).val.fst.val.snd x i +
        fderiv ℝ (fun y => F.toFun (y,t.val)) x (basisVec i) := by
    filter_upwards [W.gradient_eq] with t ht
    filter_upwards [ht] with x hx i
    have he := congrArg (fun J : HilbertVec n => J i)
      (smoothSpatialGradient_slice_eq_testSpatialGradient (hg.differentiable (by simp)) x t.val)
    change fderiv ℝ (fun y => g (y,t.val)) x (basisVec i) = testSpatialGradient g (x,t.val) i at he
    change (testSpatialGradient g (x,t.val) + W.gradient (x,t.val)) i = _
    rw [PiLp.add_apply, hx, ← he]
    exact add_comm _ _
  obtain ⟨χ,hχ,hχc,hχN,_,hχone⟩ :=
    Analysis.Internal.exists_smooth_compact_cutoff hQc hN hQN
  have hχnear : ∀ z ∈ Q, χ =ᶠ[𝓝 z] (fun _ => 1) := by
    intro z hz
    exact (eventually_nhdsSet_iff_forall.mp hχone) z (subset_closure hz)
  obtain ⟨hv,hH⟩ := boundary_zeroExtension_measurable hD u G
    hu.1.localBochnerSobolev.1 hu.1.coherent.1 k Q hQ hQt
  obtain ⟨Z,hZ,hZv,hZg⟩ := source_cutoff_global_profile_original hn hD hDb hbc p F
    W.profile W.profile_memLp W.path W.profile_eq u G huv hug N hN k horder χ hχ hχc hχN
  have hEnergy := (cutoff_profile_local_energy p u G k Q hQt χ hχnear Z hZ hZv hZg hv hH).1
  exact PParabolic.Coefficient.WeakData.of_rawEnergy (ν := ν) (Λ := Λ) hQ hEnergy MemLp.zero


set_option maxHeartbeats 1800000 in
/-- The weighted entropy time identity for the actual derivative of a correction slab. -/
private theorem correction_slab_lateral_entropy_time {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {b T : ℝ} (hT : 0 < T)
    (F : Existence.Replacement.SmoothLifting D b (b+T))
    (W : LateralEnergySlab p hD b (b+T))
    {N : Set (Space n × ℝ)} (hN : IsOpen N)
    (k : ℝ) (horder : ∀ z ∈ N, z.1 ∈ frontier D → z.2 ∈ Icc b (b+T) → F.toFun z ≤ k)
    (φ : Space n × ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hcφ : HasCompactSupport φ) (hsφ : tsupport φ ⊆ N)
    (htφ : tsupport φ ⊆ univ ×ˢ Ioo b (b+T)) (hφpos : ∀ z, 0 ≤ φ z)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ F₀ : Existence.Replacement.SmoothLifting D b (b+T),
      (∀ z ∈ tsupport φ, z ∈ closure D ×ˢ Icc b (b+T) →
        F₀.toFun =ᶠ[𝓝 z] (fun y => F.toFun y - k)) ∧
      ∃ Ld : HPath D b (b+T),
        (∀ t : FunctionSpaces.Evolution.ClosedTime b (b+T),
          (Ld t : Space n → ℝ) =ᵐ[spatialMeasure D] fun x =>
            (fderiv ℝ F₀.toFun (x,t.val)) ((0 : Space n),(1 : ℝ))) ∧
        ∃ w : Time b (b+T) → MixedGraph p hD, MemLp w p.q (timeMeasure b (b+T)) ∧
          (∀ᵐ t ∂timeMeasure b (b+T), ((w t).val.snd : Space n → ℝ) =ᵐ[spatialMeasure D]
            fun x => φ (x,t.val) * entropySlope ε ((W.profile t).val.snd x + F.toFun (x,t.val)-k)) ∧
          (∀ᵐ t ∂timeMeasure b (b+T), ∀ i : Fin n,
            (fun x => (w t).val.fst.val.snd x i) =ᵐ[spatialMeasure D] fun x =>
              φ (x,t.val) * (deriv (entropySlope ε) ((W.profile t).val.snd x + F.toFun (x,t.val)-k) *
                (if k < (W.profile t).val.snd x + F.toFun (x,t.val) then
                  (W.profile t).val.fst.val.snd x i +
                    fderiv ℝ (fun y => F.toFun (y,t.val)) x (basisVec i) else 0)) +
              entropySlope ε ((W.profile t).val.snd x + F.toFun (x,t.val)-k) *
                fderiv ℝ (fun y => φ (y,t.val)) x (basisVec i)) ∧
          (∫ t, (W.derivative t + sourceMixedAdjoint p hD (Ld.interior t)) (w t)
              ∂timeMeasure b (b+T)) =
            -(∫ t, (∫ x in D,
              (∫ r in (0 : ℝ)..((W.profile t).val.snd x + F.toFun (x,t.val)-k), entropySlope ε r) *
                fderiv ℝ φ (x,t.val) ((0 : Space n),(1 : ℝ))) ∂timeMeasure b (b+T)) := by
  let d₀ := fun t : Time 0 T => W.derivative (shiftTime b t)
  have hd₀ : MemLp d₀ p.dual.q (timeMeasure 0 T) := by
    apply MemLp.comp_of_map _ (continuous_shiftTime (H := T) b).measurable.aemeasurable
    rw [map_shiftTime]
    exact W.derivative_memLp
  have hd (t : Time b (b+T)) : d₀ (unshiftTime b t) = W.derivative t := by
    apply congrArg W.derivative
    apply Subtype.ext
    change b + (t.val-b) = t.val
    ring
  have hweak (v : MixedGraph p hD) (η : ℝ → ℝ) (hη : ContDiff ℝ (⊤ : ℕ∞) η)
      (hcη : HasCompactSupport η) (hsη : tsupport η ⊆ Ioo b (b+T)) :
      (∫ t, d₀ (unshiftTime b t) v * η t.val ∂timeMeasure b (b+T)) =
        -(∫ t, inner ℝ (sourceMixedInclusion p hD (W.profile t))
          (sourceMixedInclusion p hD v) * deriv η t.val ∂timeMeasure b (b+T)) := by
    calc
      _ = ∫ t : Time b (b+T), W.derivative t v * η t.val ∂timeMeasure b (b+T) :=
        integral_congr_ae (Eventually.of_forall fun t =>
          congrArg (fun d : StrongDual ℝ (MixedGraph p hD) => d v * η t.val) (hd t))
      _ = -(∫ t, inner ℝ (W.path.interior t) (sourceMixedInclusion p hD v) *
          deriv η t.val ∂timeMeasure b (b+T)) :=
        by linarith only [W.derivative_eq.test v η hη hcη hsη]
      _ = _ := congrArg Neg.neg (integral_congr_ae (W.profile_eq.mono fun t ht =>
        congrArg (fun v₀ : FunctionSpaces.ValueLp D =>
          inner ℝ v₀ (sourceMixedInclusion p hD v) * deriv η t.val) ht.symm))
  let H := source_weighted_entropy_time_chain hn hD hDb hT p F W.profile W.profile_memLp
    W.path W.profile_eq d₀ hd₀ hweak N hN k horder φ hφ hcφ hsφ htφ hφpos
  let F₀ := H.choose
  let hF₀ := H.choose_spec
  let Ld := hF₀.2.2.choose_spec.choose
  let hLd := hF₀.2.2.choose_spec.choose_spec
  let he := hLd.2.2.2.2 ε hε
  let w := he.choose
  let hw := he.choose_spec
  refine ⟨F₀, hF₀.2.1, Ld, hLd.2.1, w, hw.1, hw.2.1, hw.2.2.1, ?_⟩
  let hchain := hw.2.2.2.choose_spec.2.2.2.2.2.2.2.2.2.2.2.2
  refine (integral_congr_ae (Eventually.of_forall fun t => ?_)).trans hchain
  exact congrArg (fun d : StrongDual ℝ (MixedGraph p hD) =>
    (d + sourceMixedAdjoint p hD (Ld.interior t)) (w t)) (hd t).symm



/-- Pass the renormalized sign to the weak inequality of the true zero extension. -/
private theorem weak_subsolution_of_lateral_entropy_inequalities {n : ℕ} (p : Exponent)
    {ν Λ : ℝ} (A : StructureOperator n) [IsPStructure p ν Λ A]
    {D : Set (Space n)} (hD : IsOpen D) {b c : ℝ}
    {Q : Set (Space n × ℝ)} (hQt : Q ⊆ univ ×ˢ Ioo b c)
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) (k : ℝ)
    (hu : Integrable (fun z => u z - k) (volume.restrict (spaceTimeCylinder D b c)))
    (hG : MemLp G p.q (volume.restrict (spaceTimeCylinder D b c)))
    (hentropy : ∀ (φ : Analysis.smoothTestSubmodule Q), (∀ z, 0 ≤ φ.val z) →
      ∀ ε > 0, (∫ z in spaceTimeCylinder D b c,
        -(∫ r in (0 : ℝ)..(u z-k), entropySlope ε r) * testTimeDerivative φ.val z +
          entropySlope ε (u z-k) * inner ℝ (A z (G z)) (testSpatialGradient φ.val z)) ≤ 0) :
    let v := fun z : Space n × ℝ => D.indicator (fun x => max (u (x,z.2)-k) 0) z.1
    let H := fun z : Space n × ℝ => D.indicator
      (fun x => @ite (HilbertVec n) (k < u (x,z.2)) (Classical.propDecidable _) (G (x,z.2)) 0) z.1
    PParabolic.Coefficient.WeakData p A Q v H 0 →
      PParabolic.Coefficient.IsWeakSubsolutionWith p A Q v H := by
  classical
  intro v H hData
  refine ⟨hData, ?_⟩
  intro φ hφ
  let E := spaceTimeCylinder D b c
  let μ := volume.restrict E
  let d := testTimeDerivative φ.val
  let F := fun z => inner ℝ (A z (G z)) (testSpatialGradient φ.val z)
  have hc : cylinderMeasure D b c = μ := Measure.prod_restrict _ _
  have hGc : MemLp G p.q (cylinderMeasure D b c) := hc.symm ▸ hG
  have hFlux : MemLp (fun z => A z (G z)) p.dual.q μ := hc ▸
    Coefficient.Internal.memLp_flux_on_cylinder p (ν := ν) (Λ := Λ) A hGc
  have hφG : MemLp (testSpatialGradient φ.val) p.q μ := by
    have hh := memLp_testSpatialGradient_C1 (φ.property.1.of_le (by norm_num)) φ.property.2.1 p.q volume
    exact hh.mono_measure Measure.restrict_le_self
  have hF : Integrable F μ := Analysis.Internal.integrable_dual_inner p hFlux hφG
  have hd : Continuous d := (φ.property.1.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hdc : HasCompactSupport d := φ.property.2.1.fderiv_apply ℝ (0,1)
  obtain ⟨C,hC⟩ := hd.norm.bddAbove_range_of_hasCompactSupport hdc.norm
  have hlim := entropy_action_integral_tendsto μ (fun z => u z-k) F d hu hF
    hd.aestronglyMeasurable C (fun z => hC (mem_range_self z))
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hineq : (∫ z in E, -max (u z-k) 0 * d z + (if 0 < u z-k then F z else 0)) ≤ 0 :=
    le_of_tendsto hlim (hpos.mono fun ε hε => hentropy φ hφ ε hε)
  let f := fun z : Space n × ℝ => -max (u z-k) 0 * d z + (if 0 < u z-k then F z else 0)
  have hZeroField : ∀ᵐ z ∂volume, A z 0 = 0 := ae_flux_zero (p := p) (ν := ν) (Λ := Λ) (A := A)
  have heq : PParabolic.Coefficient.weakIntegrand A v H φ.val =ᵐ[volume.restrict Q]
      E.indicator f := by
    filter_upwards [hZeroField.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem hData.isOpen.measurableSet] with z hAz hz
    by_cases hzD : z.1 ∈ D
    · have hzE : z ∈ E := ⟨hzD, (hQt hz).2⟩
      change -(D.indicator (fun x => max (u (x,z.2)-k) 0) z.1) * d z +
        inner ℝ (A z (D.indicator (fun x => if k < u (x,z.2) then G (x,z.2) else 0) z.1))
          (testSpatialGradient φ.val z) = E.indicator f z
      rw [indicator_of_mem hzE, indicator_of_mem hzD, indicator_of_mem hzD]
      by_cases hk : k < u z <;> simp [f, F, sub_pos, hk, hAz]
    · have hzE : z ∉ E := fun h => hzD h.1
      change -(D.indicator (fun x => max (u (x,z.2)-k) 0) z.1) * d z +
        inner ℝ (A z (D.indicator (fun x => if k < u (x,z.2) then G (x,z.2) else 0) z.1))
          (testSpatialGradient φ.val z) = E.indicator f z
      simp only [indicator_of_notMem hzE, indicator_of_notMem hzD, hAz, neg_zero, zero_mul,
        inner_zero_left, add_zero]
  have hsupport : Function.support f ⊆ Q := by
    intro z hz
    by_contra hn
    have hcφ : z ∉ tsupport φ.val := fun hm => hn (φ.property.2.2 hm)
    have hdiff := fderiv_of_notMem_tsupport ℝ hcφ
    have hdz : d z = 0 := by simp [d, testTimeDerivative, hdiff]
    have hφGz : testSpatialGradient φ.val z = 0 := by
      ext i
      simp [testSpatialGradient, hdiff]
    apply hz
    simp [f, F, hdz, hφGz]
  simp only [Pi.zero_apply, zero_mul, integral_zero]
  have hEm : MeasurableSet E := hD.measurableSet.prod measurableSet_Ioo
  rw [integral_congr_ae heq, integral_indicator hEm, Measure.restrict_restrict hEm]
  calc
    (∫ z in E ∩ Q, f z) = ∫ z in E, f z := by
      exact (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hEm inter_subset_left
        (fun z hz => by
          by_contra hne
          exact hz.2 ⟨hz.1, hsupport hne⟩)).symm
    _ ≤ 0 := hineq

private theorem entropy_slope_nonneg {ε : ℝ} (hε : 0 < ε) (s : ℝ) : 0 ≤ entropySlope ε s :=
  le_min (div_nonneg (le_max_right _ _) hε.le) zero_le_one

private theorem entropy_slope_le_one (ε s : ℝ) : entropySlope ε s ≤ 1 := min_le_right _ _

private theorem entropy_slope_monotone {ε : ℝ} (hε : 0 < ε) : Monotone (entropySlope ε) :=
  fun _ _ hab => min_le_min_right _ (div_le_div_of_nonneg_right (max_le_max hab le_rfl) hε.le)

private theorem entropy_slope_continuous (ε : ℝ) : Continuous (entropySlope ε) :=
  ((continuous_id.max continuous_const).div_const ε).min continuous_const

private theorem entropy_primitive_continuous (ε : ℝ) :
    Continuous fun s : ℝ => ∫ r in (0 : ℝ)..s, entropySlope ε r :=
  intervalIntegral.continuous_primitive
    (fun _ _ => (entropy_slope_continuous ε).intervalIntegrable _ _) 0

private theorem entropy_primitive_abs_le {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    ‖∫ r in (0 : ℝ)..s, entropySlope ε r‖ ≤ ‖s‖ := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := s) (C := 1)
    (f := entropySlope ε) fun x _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (entropy_slope_nonneg hε x)]
      exact entropy_slope_le_one ε x
  simpa [Real.norm_eq_abs] using h

/-- The lift-derivative pairing only sees the normalized lift on the test support. -/
private theorem lift_adjoint_swap {n : ℕ} (p : Exponent) {D : Set (Space n)} (hD : IsOpen D)
    {b c : ℝ} (g F₀ φ : Space n × ℝ → ℝ) (k : ℝ)
    (hF₀ : ∀ z ∈ tsupport φ, z ∈ closure D ×ˢ Icc b c → F₀ =ᶠ[𝓝 z] fun y => g y - k)
    (L₀ Lg : HPath D b c)
    (h₀ : ∀ t : ClosedTime b c, (L₀ t : Space n → ℝ) =ᵐ[spatialMeasure D] fun x =>
      (fderiv ℝ F₀ (x,t.val)) ((0 : Space n),(1 : ℝ)))
    (hg : ∀ t : ClosedTime b c, (Lg t : Space n → ℝ) =ᵐ[spatialMeasure D] fun x =>
      (fderiv ℝ g (x,t.val)) ((0 : Space n),(1 : ℝ)))
    (t : Time b c) (w : MixedGraph p hD) (Ψ : Space n → ℝ)
    (hw : ((w.val.snd : Space n → ℝ)) =ᵐ[spatialMeasure D] fun x => φ (x,t.val) * Ψ x) :
    sourceMixedAdjoint p hD (L₀.interior t) w = sourceMixedAdjoint p hD (Lg.interior t) w := by
  change inner ℝ (L₀.interior t) (sourceMixedInclusion p hD w) =
    inner ℝ (Lg.interior t) (sourceMixedInclusion p hD w)
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h₀ (FunctionSpaces.Evolution.Time.toClosed t),
    hg (FunctionSpaces.Evolution.Time.toClosed t), hw,
    ae_restrict_mem hD.measurableSet] with x hx₀ hxg hxw hxD
  change ((sourceMixedInclusion p hD w : Space n → ℝ) x) * L₀.interior t x =
    ((sourceMixedInclusion p hD w : Space n → ℝ) x) * Lg.interior t x
  change (w.val.snd : Space n → ℝ) x * L₀.interior t x = (w.val.snd : Space n → ℝ) x * Lg.interior t x
  rw [hxw]
  by_cases hφ : φ (x,t.val) = 0
  · simp [hφ]
  · have hz : (x,t.val) ∈ tsupport φ := subset_tsupport _ hφ
    have hzc : (x,t.val) ∈ closure D ×ˢ Icc b c :=
      ⟨subset_closure hxD, Ioo_subset_Icc_self t.property⟩
    have hd : fderiv ℝ F₀ (x,t.val) = fderiv ℝ g (x,t.val) := by
      rw [(hF₀ _ hz hzc).fderiv_eq, fderiv_sub_const]
    change _ * L₀ (FunctionSpaces.Evolution.Time.toClosed t) x =
      _ * Lg (FunctionSpaces.Evolution.Time.toClosed t) x
    rw [hx₀, hxg]
    change _ * (fderiv ℝ F₀ (x,t.val)) ((0 : Space n),(1 : ℝ)) =
      _ * (fderiv ℝ g (x,t.val)) ((0 : Space n),(1 : ℝ))
    rw [hd]

/-- Pointwise coercive sign of the differentiated entropy term. -/
private theorem entropy_gradient_inner_ge {n : ℕ} (J Gz gφ gw : HilbertVec n)
    (φv d Ψ : ℝ) (k u : ℝ) (hφv : 0 ≤ φv) (hd : 0 ≤ d)
    (hcoer : 0 ≤ inner ℝ J Gz)
    (hgw : ∀ i : Fin n, gw i = φv * (d * (if k < u then Gz i else 0)) + Ψ * gφ i) :
    Ψ * inner ℝ J gφ ≤ inner ℝ J gw := by
  have hvec : gw = (φv * d) • (if k < u then Gz else 0) + Ψ • gφ := by
    ext i
    rw [hgw i]
    by_cases hk : k < u <;> simp [hk, mul_assoc]
  rw [hvec, inner_add_right, inner_smul_right, inner_smul_right]
  have : 0 ≤ (φv * d) * inner ℝ J (if k < u then Gz else 0) := by
    apply mul_nonneg (mul_nonneg hφv hd)
    by_cases hk : k < u <;> simp [hk, hcoer]
  linarith

set_option maxHeartbeats 1000000 in
private theorem dual_pairing_integrable' {ι V : Type*} [MeasurableSpace ι] [NormedAddCommGroup V]
    [NormedSpace ℝ V] (p : Exponent) {μ : Measure ι} {a : ι → V} {d : ι → StrongDual ℝ V}
    (ha : MemLp a p.q μ) (hd : MemLp d p.dual.q μ) :
    Integrable (fun x => d x (a x)) μ := by
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  let L : StrongDual ℝ V →L[ℝ] V →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ : V →L[ℝ] StrongDual ℝ V →L[ℝ] ℝ).flip
  exact memLp_one_iff_integrable.mp (L.memLp_of_bilin 1 hd ha)

private theorem iterated_integral_eq_cylinder {n : ℕ} (B : Set (Space n)) (b T : ℝ)
    (f : Space n × ℝ → ℝ) (hf : Integrable f (cylinderMeasure B b T)) :
    (∫ t, ∫ x, f (x,t.val) ∂spatialMeasure B ∂timeMeasure b T) =
      ∫ y, f y ∂cylinderMeasure B b T := by
  have hm : MemLp f 1 (cylinderMeasure B b T) := memLp_one_iff_integrable.mpr hf
  have hf' : Integrable (fun y : Space n × Time b T => f (y.1,y.2.val))
      (FunctionSpaces.Evolution.spaceTimeMeasure B b T) :=
    memLp_one_iff_integrable.mp (Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mpr hm)
  have hprod := integral_prod_symm (fun y : Space n × Time b T => f (y.1,y.2.val)) hf'
  exact hprod.symm.trans (Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure B b T f)

private theorem cylinder_sections {n : ℕ} (B : Set (Space n)) (b T : ℝ)
    (f : Space n × ℝ → ℝ) (hf : Integrable f (cylinderMeasure B b T)) :
    (∀ᵐ t ∂timeMeasure b T, Integrable (fun x => f (x,t.val)) (spatialMeasure B)) ∧
      Integrable (fun t : Time b T => ∫ x, f (x,t.val) ∂spatialMeasure B) (timeMeasure b T) := by
  have hm : MemLp f 1 (cylinderMeasure B b T) := memLp_one_iff_integrable.mpr hf
  have hf' : Integrable (fun y : Space n × Time b T => f (y.1,y.2.val))
      (FunctionSpaces.Evolution.spaceTimeMeasure B b T) :=
    memLp_one_iff_integrable.mp (Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mpr hm)
  exact ⟨hf'.prod_left_ae, hf'.integral_prod_right⟩

private theorem cylinder_ae_sections {n : ℕ} (B : Set (Space n)) (b T : ℝ)
    {P : Space n × ℝ → Prop} (h : ∀ᵐ z ∂volume, P z) :
    ∀ᵐ t ∂timeMeasure b T, ∀ᵐ x ∂spatialMeasure B, P (x,t.val) := by
  have hc : ∀ᵐ z ∂cylinderMeasure B b T, P z := by
    rw [show cylinderMeasure B b T = volume.restrict (B ×ˢ Ioo b T) from Measure.prod_restrict _ _]
    exact ae_restrict_of_ae h
  have hs := Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mpr hc
  exact Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hs

set_option maxHeartbeats 1600000 in
/-- Renormalized sign of the positive truncation across the lateral boundary. -/
private theorem lateral_entropy_sign {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    {ν Λ : ℝ} (A : StructureOperator n) [IsPStructure p ν Λ A]
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {b T : ℝ} (hT : 0 < T)
    (g : Space n × ℝ → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (W : LateralEnergySlab p hD b (b+T))
    (Lg : HPath D b (b+T))
    (hLg : ∀ t : ClosedTime b (b+T), (Lg t : Space n → ℝ) =ᵐ[spatialMeasure D] fun x =>
      (fderiv ℝ g (x,t.val)) ((0 : Space n),(1 : ℝ)))
    (hbal : ∀ᵐ t ∂timeMeasure b (b+T), ∀ ψ : MixedGraph p hD,
      Integrable (fun x => inner ℝ (A (x,t.val) ((testSpatialGradient g + W.gradient) (x,t.val)))
        (ψ.val.fst.val.snd x)) (spatialMeasure D) ∧
      (W.derivative t + sourceMixedAdjoint p hD (Lg.interior t)) ψ =
        -(∫ x in D, inner ℝ (A (x,t.val) ((testSpatialGradient g + W.gradient) (x,t.val)))
          (ψ.val.fst.val.snd x)))
    (k : ℝ)
    (hum : Integrable (fun z => (g + W.value) z - k)
      (volume.restrict (spaceTimeCylinder D b (b+T))))
    (hGm : MemLp (testSpatialGradient g + W.gradient) p.q
      (volume.restrict (spaceTimeCylinder D b (b+T))))
    {N Q : Set (Space n × ℝ)} (hN : IsOpen N) (hQN : Q ⊆ N) (hQt : Q ⊆ univ ×ˢ Ioo b (b+T))
    (horder : ∀ z ∈ N, z.1 ∈ frontier D → z.2 ∈ Icc b (b+T) → g z ≤ k) :
    ∀ (φ : Analysis.smoothTestSubmodule Q), (∀ z, 0 ≤ φ.val z) →
      ∀ ε > 0, (∫ z in spaceTimeCylinder D b (b+T),
        -(∫ r in (0 : ℝ)..((g + W.value) z-k), entropySlope ε r) * testTimeDerivative φ.val z +
          entropySlope ε ((g + W.value) z-k) *
            inner ℝ (A z ((testSpatialGradient g + W.gradient) z))
              (testSpatialGradient φ.val z)) ≤ 0 := by
  intro φ hφ ε hε
  let u := g + W.value
  let G := testSpatialGradient g + W.gradient
  let E := spaceTimeCylinder D b (b+T)
  let μ := timeMeasure b (b+T)
  let μx := spatialMeasure D
  let Ψ := entropySlope ε
  let Ψt := fun s : ℝ => ∫ r in (0 : ℝ)..s, entropySlope ε r
  let dφ := testTimeDerivative φ.val
  let gφ := testSpatialGradient φ.val
  let a := fun z => Ψt (u z - k) * dφ z
  let bf := fun z => Ψ (u z - k) * inner ℝ (A z (G z)) (gφ z)
  let F : Existence.Replacement.SmoothLifting D b (b+T) :=
    ⟨g, univ, isOpen_univ, subset_univ _, hg.contDiffOn⟩
  have hφs : ContDiff ℝ (⊤ : ℕ∞) φ.val := φ.property.1
  obtain ⟨F₀, hF₀, Ld, hLd, w, hwm, hwv, hwg, hchain⟩ :=
    correction_slab_lateral_entropy_time hn p hD hDb hT F W hN k horder φ.val hφs
      φ.property.2.1 (φ.property.2.2.trans hQN) (φ.property.2.2.trans hQt) hφ ε hε
  have hc : cylinderMeasure D b (b+T) = volume.restrict E := Measure.prod_restrict _ _
  have hd : Continuous dφ :=
    (φ.property.1.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hdc : HasCompactSupport dφ := φ.property.2.1.fderiv_apply ℝ (0,1)
  obtain ⟨C,hC⟩ := hd.norm.bddAbove_range_of_hasCompactSupport hdc.norm
  have ha : Integrable a (volume.restrict E) := by
    refine (hum.norm.mul_const C).mono' (((entropy_primitive_continuous ε).comp_aestronglyMeasurable
      hum.aestronglyMeasurable).mul hd.aestronglyMeasurable) (Eventually.of_forall fun z => ?_)
    change ‖Ψt (u z - k) * dφ z‖ ≤ ‖u z - k‖ * C
    rw [norm_mul]
    exact mul_le_mul (entropy_primitive_abs_le hε _) (hC (mem_range_self z)) (norm_nonneg _)
      (norm_nonneg _)
  have hFlux : MemLp (fun z => A z (G z)) p.dual.q (volume.restrict E) := by
    have h := Coefficient.Internal.memLp_flux_on_cylinder p (ν := ν) (Λ := Λ) A
      (show MemLp G p.q (cylinderMeasure D b (b+T)) by rw [hc]; exact hGm)
    rw [hc] at h
    exact h
  have hφG : MemLp gφ p.q (volume.restrict E) := by
    have hh := Equation.Internal.LocalEnergy.Weak.Renormalized.memLp_testSpatialGradient_C1
      (φ.property.1.of_le (by norm_num)) φ.property.2.1 p.q volume
    exact hh.mono_measure Measure.restrict_le_self
  have hFi : Integrable (fun z => inner ℝ (A z (G z)) (gφ z)) (volume.restrict E) :=
    Analysis.Internal.integrable_dual_inner p hFlux hφG
  have hb : Integrable bf (volume.restrict E) := by
    refine hFi.norm.mono' (((entropy_slope_continuous ε).comp_aestronglyMeasurable
      hum.aestronglyMeasurable).mul hFi.aestronglyMeasurable) (Eventually.of_forall fun z => ?_)
    change ‖Ψ (u z - k) * inner ℝ (A z (G z)) (gφ z)‖ ≤ ‖inner ℝ (A z (G z)) (gφ z)‖
    rw [norm_mul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (entropy_slope_nonneg hε _)]
    exact entropy_slope_le_one ε _
  have hac : Integrable a (cylinderMeasure D b (b+T)) := by rw [hc]; exact ha
  have hbc : Integrable bf (cylinderMeasure D b (b+T)) := by rw [hc]; exact hb
  obtain ⟨-, -⟩ := cylinder_sections D b (b+T) a hac
  obtain ⟨hbsec, hbi⟩ := cylinder_sections D b (b+T) bf hbc
  have huv : ∀ᵐ t ∂μ, ∀ᵐ x ∂μx,
      (W.profile t).val.snd x + F.toFun (x,t.val) = u (x,t.val) := by
    filter_upwards [W.profile_eq, W.value_eq] with t ht ht'
    filter_upwards [ht'] with x hx
    have hprofile : (W.profile t).val.snd = W.path.interior t := ht
    change _ = g (x,t.val) + W.value (x,t.val)
    rw [hprofile, hx, add_comm]
  have hug : ∀ᵐ t ∂μ, ∀ᵐ x ∂μx, ∀ i : Fin n,
      (W.profile t).val.fst.val.snd x i +
        fderiv ℝ (fun y => F.toFun (y,t.val)) x (basisVec i) = G (x,t.val) i := by
    filter_upwards [W.gradient_eq] with t ht
    filter_upwards [ht] with x hx i
    have he := congrArg (fun J : HilbertVec n => J i)
      (smoothSpatialGradient_slice_eq_testSpatialGradient (hg.differentiable (by simp)) x t.val)
    change fderiv ℝ (fun y => g (y,t.val)) x (basisVec i) = testSpatialGradient g (x,t.val) i at he
    change _ = (testSpatialGradient g (x,t.val) + W.gradient (x,t.val)) i
    rw [PiLp.add_apply, hx, ← he]
    exact add_comm _ _
  have hcoer := cylinder_ae_sections D b (b+T)
    (IsPStructure.coercive (p := p) (ν := ν) (Λ := Λ) (𝒜 := A))
  have hνpos : 0 < ν := IsPStructure.ν_pos (p := p) (Λ := Λ) (𝒜 := A)
  have hstep : ∀ᵐ t ∂μ, (W.derivative t + sourceMixedAdjoint p hD (Ld.interior t)) (w t) ≤
      -(∫ x, bf (x,t.val) ∂μx) := by
    filter_upwards [hbal, huv, hug, hcoer, hwv, hwg, hbsec] with t hbt hut hgt hct hvt hgwt hbst
    have hswap := lift_adjoint_swap p hD g F₀.toFun φ.val k hF₀ Ld Lg hLd hLg t (w t)
      (fun x => entropySlope ε ((W.profile t).val.snd x + F.toFun (x,t.val)-k)) hvt
    have hE : (W.derivative t + sourceMixedAdjoint p hD (Ld.interior t)) (w t) =
        (W.derivative t + sourceMixedAdjoint p hD (Lg.interior t)) (w t) := by
      simp only [add_apply, hswap]
    rw [hE, (hbt (w t)).2]
    apply neg_le_neg
    apply integral_mono_ae hbst (hbt (w t)).1
    have hgw' := ae_all_iff.mpr hgwt
    filter_upwards [hut, hgt, hct, hgw'] with x hux hgx hcx hwx
    have hdiff : Differentiable ℝ φ.val := hφs.differentiable (by simp)
    apply entropy_gradient_inner_ge _ (G (x,t.val)) (gφ (x,t.val)) _ (φ.val (x,t.val))
      (deriv Ψ (u (x,t.val) - k)) (Ψ (u (x,t.val) - k)) k (u (x,t.val)) (hφ _)
      (entropy_slope_monotone hε).deriv_nonneg
    · exact (mul_nonneg hνpos.le (Real.rpow_nonneg (norm_nonneg _) _)).trans (hcx _)
    · intro i
      have hgi := congrArg (fun J : HilbertVec n => J i)
        (smoothSpatialGradient_slice_eq_testSpatialGradient hdiff x t.val)
      change fderiv ℝ (fun y => φ.val (y,t.val)) x (basisVec i) = gφ (x,t.val) i at hgi
      rw [hwx i, hux, hgx i, hgi]
  have hEint : Integrable
      (fun t => (W.derivative t + sourceMixedAdjoint p hD (Ld.interior t)) (w t)) μ := by
    have hl : MemLp (fun t => sourceMixedAdjoint p hD (Ld.interior t)) p.dual.q μ :=
      (sourceMixedAdjoint p hD).comp_memLp' (Ld.memLp_interior p.dual.q)
    have he := (Dirichlet.Internal.Resolutivity.Dirichlet.memLp_dual_add_integrable
      μ p.dual.q p.dual.q_one_lt.le W.derivative _ W.derivative_memLp hl).1
    exact dual_pairing_integrable' p hwm he
  have hbi' : Integrable (fun t => -(∫ x, bf (x,t.val) ∂μx)) μ := hbi.neg
  have hmono := integral_mono_ae hEint hbi' hstep
  rw [hchain, integral_neg] at hmono
  have hA : (∫ t, (∫ x in D,
      (∫ r in (0 : ℝ)..((W.profile t).val.snd x + F.toFun (x,t.val)-k), entropySlope ε r) *
        fderiv ℝ φ.val (x,t.val) ((0 : Space n),(1 : ℝ))) ∂μ) =
      ∫ t, ∫ x, a (x,t.val) ∂μx ∂μ := by
    apply integral_congr_ae
    filter_upwards [huv] with t ht
    apply integral_congr_ae
    filter_upwards [ht] with x hx
    change _ = Ψt (u (x,t.val) - k) * dφ (x,t.val)
    rw [← hx]
    rfl
  rw [hA] at hmono
  have h1 := iterated_integral_eq_cylinder D b (b+T) a hac
  have h2 := iterated_integral_eq_cylinder D b (b+T) bf hbc
  rw [hc] at h1 h2
  have hgoal : (∫ z in E, (-(Ψt (u z - k)) * dφ z + bf z)) =
      -(∫ z in E, a z) + ∫ z in E, bf z := by
    rw [← integral_neg, ← integral_add (f := fun z => -a z) (g := bf) ha.neg hb]
    apply integral_congr_ae
    filter_upwards with z
    simp only [a, neg_mul]
  change (∫ z in E, (-(Ψt (u z - k)) * dφ z + bf z)) ≤ 0
  rw [hgoal]
  change -(∫ t, ∫ x, a (x,t.val) ∂μx ∂μ) ≤ -(∫ t, ∫ x, bf (x,t.val) ∂μx ∂μ) at hmono
  linarith

set_option maxHeartbeats 600000 in
/-- The mixed balance of a slab solution with the derivative of its actual smooth lift. -/
private theorem lateral_lift_balance {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    {ν Λ : ℝ} (A : StructureOperator n) [IsPStructure p ν Λ A]
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) {b c : ℝ}
    (g : Space n × ℝ → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (W : LateralEnergySlab p hD b c)
    (hu : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D b c)
      (g + W.value) (testSpatialGradient g + W.gradient)) :
    ∃ Lg : HPath D b c,
      (∀ t : ClosedTime b c, (Lg t : Space n → ℝ) =ᵐ[spatialMeasure D] fun x =>
        (fderiv ℝ g (x,t.val)) ((0 : Space n),(1 : ℝ))) ∧
      (∀ᵐ t ∂timeMeasure b c, ∀ ψ : MixedGraph p hD,
        Integrable (fun x => inner ℝ (A (x,t.val) ((testSpatialGradient g + W.gradient) (x,t.val)))
          (ψ.val.fst.val.snd x)) (spatialMeasure D) ∧
        (W.derivative t + sourceMixedAdjoint p hD (Lg.interior t)) ψ =
          -(∫ x in D, inner ℝ (A (x,t.val) ((testSpatialGradient g + W.gradient) (x,t.val)))
            (ψ.val.fst.val.snd x))) ∧
      HasEnergyOn p D b c (g + W.value) (testSpatialGradient g + W.gradient) := by
  have hDc : IsCompact (closure D) := hDb.isCompact_closure
  let F : Existence.Replacement.SmoothLifting D b c :=
    ⟨g, univ, isOpen_univ, subset_univ _, hg.contDiffOn⟩
  let hpaths := orderedLift_hpath_and_timeDerivative hD hDb F
  let L := Classical.choose hpaths
  let Ld := Classical.choose (Classical.choose_spec hpaths)
  have hL := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hpaths))).1
  have hLd := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hpaths))).2.1
  obtain ⟨he, hder⟩ := smooth_dirichlet_derivative_add p hD hDb F W L Ld hL hLd
  have hval : ∀ᵐ t ∂timeMeasure b c, (fun x => (g + W.value) (x,t.val)) =ᵐ[spatialMeasure D]
      (W.path + L).interior t := by
    filter_upwards [W.value_eq] with t ht
    change _ =ᵐ[spatialMeasure D] (W.path.interior t + L.interior t : FunctionSpaces.ValueLp D)
    filter_upwards [ht, hL (Time.toClosed t), Lp.coeFn_add (W.path.interior t) (L.interior t)]
      with x hx hl ha
    change g (x,t.val) + W.value (x,t.val) = _
    rw [ha, Pi.add_apply, ← hx, show L.interior t x = g (x,t.val) from hl, add_comm]
  have henergy := HasEnergyOn.Internal.add_raw hD hDb (smooth_dirichlet_lift_energy p hD hDc g hg)
    W.energy
  exact ⟨Ld, hLd, structural_solution_mixed_balance hn p (ν := ν) (Λ := Λ)
    A hD hDb _ _ hu henergy.gradient_memLp (W.path + L) _ he hder hval, henergy⟩

set_option maxHeartbeats 800000 in
/-- The positive truncation above a lateral level is a weak subsolution across the lateral
boundary near that level. -/
private theorem lateral_positive_subsolution {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    {ν Λ : ℝ} (A : StructureOperator n) [IsPStructure p ν Λ A]
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {b c : ℝ} (hbc : b < c)
    (g : Space n × ℝ → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (W : LateralEnergySlab p hD b c)
    (hu : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D b c)
      (g + W.value) (testSpatialGradient g + W.gradient))
    {N Q : Set (Space n × ℝ)} (hN : IsOpen N) (hQ : IsOpen Q)
    (hQc : IsCompact (closure Q)) (hQN : closure Q ⊆ N)
    (hQt : Q ⊆ univ ×ˢ Ioo b c)
    (k : ℝ) (horder : ∀ z ∈ N, z.1 ∈ frontier D → z.2 ∈ Icc b c → g z ≤ k) :
    let u := g + W.value
    let G := testSpatialGradient g + W.gradient
    let v := fun z : Space n × ℝ => D.indicator (fun x => max (u (x,z.2)-k) 0) z.1
    let H := fun z : Space n × ℝ => D.indicator
      (fun x => @ite (HilbertVec n) (k < u (x,z.2)) (Classical.propDecidable _) (G (x,z.2)) 0) z.1
    PParabolic.Coefficient.IsWeakSubsolutionWith p A Q v H := by
  intro u G v H
  have hData := correction_slab_lateral_truncation_energy hn p (ν := ν) (Λ := Λ) A hD hDb hbc g hg W hu hN hQ hQc
    hQN hQt k horder
  obtain ⟨T, hT, rfl⟩ : ∃ T, 0 < T ∧ c = b + T := ⟨c - b, sub_pos.mpr hbc, by ring⟩
  obtain ⟨Lg, hLg, hbal, henergy⟩ := lateral_lift_balance hn p (ν := ν) (Λ := Λ) A hD hDb g hg W hu
  have hc : cylinderMeasure D b (b+T) = volume.restrict (spaceTimeCylinder D b (b+T)) :=
    Measure.prod_restrict _ _
  have hfin : IsFiniteMeasure (volume.restrict (spaceTimeCylinder D b (b+T))) :=
    isFiniteMeasure_restrict.mpr ((hDb.prod (Metric.isBounded_Ioo b (b+T))).measure_lt_top.ne)
  have huM : MemLp u p.q (volume.restrict (spaceTimeCylinder D b (b+T))) := by
    rw [← hc]; exact henergy.value_memLp
  have hGM : MemLp G p.q (volume.restrict (spaceTimeCylinder D b (b+T))) := by
    rw [← hc]; exact henergy.gradient_memLp
  have hum : Integrable (fun z => u z - k) (volume.restrict (spaceTimeCylinder D b (b+T))) :=
    (huM.integrable p.q_one_lt.le).sub (integrable_const k)
  exact weak_subsolution_of_lateral_entropy_inequalities p (ν := ν) (Λ := Λ) A hD hQt u G k hum hGM
    (lateral_entropy_sign hn p (ν := ν) (Λ := Λ) A hD hDb hT g hg W Lg hLg hbal k hum hGM hN
      (subset_closure.trans hQN) hQt horder) hData

set_option maxHeartbeats 600000 in
/-- The negated correction slab. -/
private noncomputable def correctionSlabNeg {n : ℕ} {p : Exponent} {D : Set (Space n)} {hD : IsOpen D}
    {b c : ℝ} (W : LateralEnergySlab p hD b c) : LateralEnergySlab p hD b c where
  value := -W.value
  gradient := -W.gradient
  path := -W.path
  profile := -W.profile
  derivative := -W.derivative
  profile_memLp := W.profile_memLp.neg
  derivative_memLp := W.derivative_memLp.neg
  energy := HasEnergyOn.Internal.neg_value_gradient (h := W.energy)
  derivative_eq := by
    constructor
    intro v θ hθ hcθ hsθ
    have h := W.derivative_eq.test v θ hθ hcθ hsθ
    have h₁ : (∫ t, inner ℝ ((-W.path).interior t) (sourceMixedInclusion p hD v) * deriv θ t.val
        ∂timeMeasure b c) =
        -(∫ t, inner ℝ (W.path.interior t) (sourceMixedInclusion p hD v) * deriv θ t.val
          ∂timeMeasure b c) := by
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards with t
      change inner ℝ (-(W.path.interior t)) (sourceMixedInclusion p hD v) * deriv θ t.val = _
      rw [inner_neg_left, neg_mul]
    have h₂ : (∫ t, (-W.derivative) t v * θ t.val ∂timeMeasure b c) =
        -(∫ t, W.derivative t v * θ t.val ∂timeMeasure b c) := by
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards with t
      change (-(W.derivative t)) v * θ t.val = _
      rw [neg_apply, neg_mul]
    rw [h₁, h₂, h]
  profile_eq := by
    filter_upwards [W.profile_eq] with t ht
    change sourceMixedInclusion p hD (-(W.profile t)) = -(W.path.interior t)
    rw [map_neg, ht]
  value_eq := by
    filter_upwards [W.value_eq] with t ht
    change _ =ᵐ[spatialMeasure D] ((-(W.path.interior t) : FunctionSpaces.ValueLp D) : Space n → ℝ)
    filter_upwards [ht, Lp.coeFn_neg (W.path.interior t)] with x hx hn
    rw [hn]
    change -W.value (x,t.val) = -((W.path.interior t : Space n → ℝ) x)
    rw [hx]
  gradient_eq := by
    filter_upwards [W.gradient_eq] with t ht
    change _ =ᵐ[spatialMeasure D]
      ((-((W.profile t).val.fst.val.snd) : Lp (HilbertVec n) p.q (spatialMeasure D)) :
        Space n → HilbertVec n)
    filter_upwards [ht, Lp.coeFn_neg ((W.profile t).val.fst.val.snd)] with x hx hn
    rw [hn]
    change -W.gradient (x,t.val) = -(((W.profile t).val.fst.val.snd : Space n → HilbertVec n) x)
    rw [hx]

set_option maxHeartbeats 800000 in
/-- The positive truncation below a lateral level, obtained from the negated solution. -/
private theorem lateral_negative_subsolution {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    {ν Λ : ℝ} (A : StructureOperator n) [IsPStructure p ν Λ A]
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {b c : ℝ} (hbc : b < c)
    (g : Space n × ℝ → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (W : LateralEnergySlab p hD b c)
    (hu : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D b c)
      (g + W.value) (testSpatialGradient g + W.gradient))
    {N Q : Set (Space n × ℝ)} (hN : IsOpen N) (hQ : IsOpen Q)
    (hQc : IsCompact (closure Q)) (hQN : closure Q ⊆ N)
    (hQt : Q ⊆ univ ×ˢ Ioo b c)
    (k : ℝ) (horder : ∀ z ∈ N, z.1 ∈ frontier D → z.2 ∈ Icc b c → k ≤ g z) :
    let u := g + W.value
    let G := testSpatialGradient g + W.gradient
    let v := fun z : Space n × ℝ => D.indicator (fun x => max (k - u (x,z.2)) 0) z.1
    let H := fun z : Space n × ℝ => D.indicator
      (fun x => @ite (HilbertVec n) (u (x,z.2) < k) (Classical.propDecidable _) (-G (x,z.2)) 0) z.1
    PParabolic.Coefficient.IsWeakSubsolutionWith p A Q v H := by
  intro u G v H
  have hgrad : testSpatialGradient (-g) = -testSpatialGradient g := by
    funext z
    ext i
    simp [testSpatialGradient, fderiv_neg]
  have hu' : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D b c)
      ((-g) + (correctionSlabNeg W).value)
      (testSpatialGradient (-g) + (correctionSlabNeg W).gradient) := by
    have h := hu.neg (ν := ν) (Λ := Λ)
    rw [neg_zero, neg_add, neg_add, ← hgrad] at h
    exact h
  have h := lateral_positive_subsolution hn p (ν := ν) (Λ := Λ) A hD hDb hbc (-g) hg.neg
    (correctionSlabNeg W) hu' hN hQ hQc hQN hQt (-k)
    (fun z hz hzD hzt => neg_le_neg (horder z hz hzD hzt))
  have hv : v = fun z : Space n × ℝ => D.indicator
      (fun x => max (((-g) + (correctionSlabNeg W).value) (x,z.2) - -k) 0) z.1 := by
    funext z
    apply congrArg (fun f : Space n → ℝ => D.indicator f z.1)
    funext x
    change max (k - (g (x,z.2) + W.value (x,z.2))) 0 = max (-g (x,z.2) + -W.value (x,z.2) - -k) 0
    congr 1
    ring
  have hH : H = fun z : Space n × ℝ => D.indicator
      (fun x => @ite (HilbertVec n) (-k < ((-g) + (correctionSlabNeg W).value) (x,z.2))
        (Classical.propDecidable _)
        ((testSpatialGradient (-g) + (correctionSlabNeg W).gradient) (x,z.2)) 0) z.1 := by
    funext z
    apply congrArg (fun f : Space n → HilbertVec n => D.indicator f z.1)
    funext x
    have hc : (u (x,z.2) < k) ↔ (-k < ((-g) + (correctionSlabNeg W).value) (x,z.2)) := by
      change g (x,z.2) + W.value (x,z.2) < k ↔ -k < -g (x,z.2) + -W.value (x,z.2)
      constructor <;> intro h <;> linarith
    have hG : -G (x,z.2) = (testSpatialGradient (-g) + (correctionSlabNeg W).gradient) (x,z.2) := by
      rw [hgrad]
      change -(testSpatialGradient g (x,z.2) + W.gradient (x,z.2)) =
        -testSpatialGradient g (x,z.2) + -W.gradient (x,z.2)
      rw [neg_add]
    simp only [hc, hG]
  rw [hv, hH]
  exact h

private theorem exists_lateral_collar {n : ℕ} {b c : ℝ} {N : Set (Space n × ℝ)} (hN : IsOpen N)
    {ζ : Space n × ℝ} (hζ : ζ ∈ N) (hNt : N ⊆ univ ×ˢ Ioo b c) :
    ∃ Q : Set (Space n × ℝ), ζ ∈ Q ∧ IsOpen Q ∧ IsCompact (closure Q) ∧ closure Q ⊆ N ∧
      Q ⊆ univ ×ˢ Ioo b c := by
  obtain ⟨r, hr, hrN⟩ := Metric.isOpen_iff.mp hN ζ hζ
  have hcl : closure (Metric.ball ζ (r/2)) ⊆ N :=
    (Metric.closure_ball_subset_closedBall).trans
      ((Metric.closedBall_subset_ball (by linarith)).trans hrN)
  exact ⟨Metric.ball ζ (r/2), Metric.mem_ball_self (by linarith), Metric.isOpen_ball,
    (isCompact_closedBall ζ (r/2)).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall, hcl, subset_closure.trans (hcl.trans hNt)⟩

/-- Signed weak zero extensions at every lateral point and every positive level gap. -/
private theorem lateral_signed_collars {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    {ν Λ : ℝ} (A : StructureOperator n) [IsPStructure p ν Λ A]
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {b c : ℝ} (hbc : b < c)
    (g : Space n × ℝ → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (W : LateralEnergySlab p hD b c)
    (hu : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D b c)
      (g + W.value) (testSpatialGradient g + W.gradient)) :
    (∀ ζ ∈ frontier D ×ˢ Ioo b c, ∀ δ > 0,
      ∃ V : Set (Space n × ℝ), ζ ∈ V ∧ V ⊆ univ ×ˢ Ioo b c ∧
        ∃ G : Space n × ℝ → HilbertVec n,
          PParabolic.Coefficient.IsWeakSubsolutionWith p A V
            ((Prod.fst ⁻¹' D).indicator (fun z => max ((g + W.value) z-(g ζ+δ)) 0)) G) ∧
    (∀ ζ ∈ frontier D ×ˢ Ioo b c, ∀ δ > 0,
      ∃ V : Set (Space n × ℝ), ζ ∈ V ∧ V ⊆ univ ×ˢ Ioo b c ∧
        ∃ G : Space n × ℝ → HilbertVec n,
          PParabolic.Coefficient.IsWeakSubsolutionWith p A V
            ((Prod.fst ⁻¹' D).indicator (fun z => max (g ζ-δ-(g + W.value) z) 0)) G) := by
  have hNt : IsOpen (univ ×ˢ Ioo b c : Set (Space n × ℝ)) := isOpen_univ.prod isOpen_Ioo
  constructor
  · intro ζ hζ δ hδ
    let N := {z : Space n × ℝ | g z < g ζ + δ} ∩ univ ×ˢ Ioo b c
    have hN : IsOpen N := (isOpen_lt hg.continuous continuous_const).inter hNt
    have hζN : ζ ∈ N := ⟨by change g ζ < g ζ + δ; linarith, mem_univ _, hζ.2⟩
    obtain ⟨Q, hζQ, hQ, hQc, hQN, hQt⟩ := exists_lateral_collar hN hζN inter_subset_right
    exact ⟨Q, hζQ, hQt, _, lateral_positive_subsolution hn p (ν := ν) (Λ := Λ) A hD hDb hbc g hg
      W hu hN hQ hQc hQN hQt (g ζ + δ) (fun z hz _ _ => hz.1.le)⟩
  · intro ζ hζ δ hδ
    let N := {z : Space n × ℝ | g ζ - δ < g z} ∩ univ ×ˢ Ioo b c
    have hN : IsOpen N := (isOpen_lt continuous_const hg.continuous).inter hNt
    have hζN : ζ ∈ N := ⟨by change g ζ - δ < g ζ; linarith, mem_univ _, hζ.2⟩
    obtain ⟨Q, hζQ, hQ, hQc, hQN, hQt⟩ := exists_lateral_collar hN hζN inter_subset_right
    exact ⟨Q, hζQ, hQt, _, lateral_negative_subsolution hn p (ν := ν) (Λ := Λ) A hD hDb hbc g hg
      W hu hN hQ hQc hQN hQt (g ζ - δ) (fun z hz _ _ => hz.1.le)⟩

private def mixedGraphProjection {n : ℕ} (p : Exponent) {D : Set (Space n)}
    (hD : IsOpen D) : MixedGraph p hD →L[ℝ] SobolevZero p hD :=
  (WithLp.fstL 1 ℝ (SobolevZero p hD) (ValueLp D)).comp (MixedGraph p hD).subtypeL

private theorem mixed_graph_projection_equiv {n : ℕ} (hn : 2 ≤ n) (p : Exponent) {D : Set (Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hp' : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) :
    ∃ E : MixedGraph p hD ≃L[ℝ] SobolevZero p hD, ∀ v, E v = v.val.fst := by
  let fst := mixedGraphProjection p hD
  have hfst : Function.Bijective fst := by
    constructor
    · intro v w h
      change v.val.fst = w.val.fst at h
      apply (FunctionSpaces.Internal.sourceMixedInclusion_injective p hD)
      apply Lp.ext
      have hv : (v.val.fst.val.fst : Space n → ℝ) =ᵐ[spatialMeasure D] v.val.snd := v.property
      have hw : (w.val.fst.val.fst : Space n → ℝ) =ᵐ[spatialMeasure D] w.val.snd := w.property
      rw [h] at hv
      exact hv.symm.trans hw
    · intro v
      let hv := FunctionSpaces.ZeroTraceClass.value_memLp_two hn hD hDb p hp' v
      exact ⟨⟨WithLp.toLp 1 (v, hv.toLp _), hv.coeFn_toLp.symm⟩, rfl⟩
  let E := (LinearEquiv.ofBijective fst.toLinearMap hfst).toContinuousLinearEquivOfContinuous
    fst.continuous
  exact ⟨E, fun _ => rfl⟩

private theorem lateral_mixed_profile_local {n : ℕ} (hn : 2 ≤ n) (p : Exponent) {D : Set (Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hp' : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {a b : ℝ} {w : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (P : HPath D a b) (hzero : HasZeroLateralProfileOn p hD (Ioo a b) w G)
    (hP : ∀ t : ClosedTime a b, IsIdentifiedSlice w P t) :
    ∃ z : Time a b → MixedGraph p hD, MemLp z p.q (timeMeasure a b) ∧
      (∀ᵐ t ∂timeMeasure a b, sourceMixedInclusion p hD (z t) = P.interior t) ∧
      (∀ᵐ t ∂timeMeasure a b, (fun x => G (x,t.val)) =ᵐ[spatialMeasure D]
        ((z t).val.fst.val.snd : Space n → HilbertVec n)) := by
  obtain ⟨z, hz, hzrep⟩ := hzero
  obtain ⟨E, hE⟩ := mixed_graph_projection_equiv hn p hD hDb hp'
  let zM (t : Time a b) := E.symm (z t.val)
  have hw : MemLp zM p.q (timeMeasure a b) :=
    E.symm.toContinuousLinearMap.comp_memLp' (memLp_timeMeasure_iff.mpr hz)
  have hwfst (t : Time a b) : (zM t).val.fst = z t.val :=
    (hE (zM t)).symm.trans (E.apply_symm_apply _)
  have hzrep' := ae_timeMeasure_iff.mpr hzrep
  have hpv : ∀ᵐ t ∂timeMeasure a b, sourceMixedInclusion p hD (zM t) = P.interior t := by
    filter_upwards [hzrep'] with t ht
    apply Lp.ext
    have hh : ((zM t).val.fst.val.fst : Space n → ℝ) =ᵐ[spatialMeasure D] (zM t).val.snd :=
      (zM t).property
    rw [hwfst] at hh
    exact hh.symm.trans (ht.1.trans (hP (Time.toClosed t)))
  refine ⟨zM, hw, hpv, ?_⟩
  filter_upwards [hzrep'] with t ht
  rw [hwfst]
  exact ht.2.symm

public theorem _root_.PParabolic.Coefficient.Internal.lateral_mixed_profile
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) {D : Set (Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hp' : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {a b : ℝ} {w : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (P : HPath D a b) (hzero : HasZeroLateralProfileOn p hD (Ioo a b) w G)
    (hP : ∀ t : ClosedTime a b, IsIdentifiedSlice w P t) :
    ∃ z : Time a b → MixedGraph p hD, MemLp z p.q (timeMeasure a b) ∧
      (∀ᵐ t ∂timeMeasure a b, sourceMixedInclusion p hD (z t) = P.interior t) ∧
      (∀ᵐ t ∂timeMeasure a b, (fun x => G (x,t.val)) =ᵐ[spatialMeasure D]
        ((z t).val.fst.val.snd : Space n → HilbertVec n)) :=
  PParabolic.Coefficient.Internal.lateral_mixed_profile_local hn p hD hDb hp' P hzero hP

private def mixedGraphToDirichlet {n : ℕ} (hn : 2 ≤ n) (p : Exponent) {D : Set (Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) :
    MixedGraph p hD →L[ℝ] DirichletSpace hn p hD hDb := by
  let fst := mixedGraphProjection p hD
  let Jₗ : MixedGraph p hD →ₗ[ℝ] DirichletSpace hn p hD hDb :=
    DirichletSpace.classLinearEquiv.symm.toLinearMap.comp fst.toLinearMap
  refine Jₗ.mkContinuous 1 (fun v => ?_)
  rw [DirichletSpace.norm_eq_gradient, one_mul]
  change ‖v.val.fst.val.snd‖ ≤ ‖v.val‖
  exact (WithLp.norm_snd_le _ v.val.fst.val).trans (WithLp.norm_fst_le _ v.val)

public abbrev _root_.PParabolic.Coefficient.Internal.mixedGraph_toDirichlet
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) {D : Set (Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) :
    MixedGraph p hD →L[ℝ] DirichletSpace hn p hD hDb := by
  let fst : MixedGraph p hD →L[ℝ] SobolevZero p hD :=
    (WithLp.fstL 1 ℝ (SobolevZero p hD) (ValueLp D)).comp (MixedGraph p hD).subtypeL
  let Jₗ : MixedGraph p hD →ₗ[ℝ] DirichletSpace hn p hD hDb :=
    DirichletSpace.classLinearEquiv.symm.toLinearMap.comp fst.toLinearMap
  refine Jₗ.mkContinuous 1 (fun v => ?_)
  rw [DirichletSpace.norm_eq_gradient, one_mul]
  change ‖v.val.fst.val.snd‖ ≤ ‖v.val‖
  exact (WithLp.norm_snd_le _ v.val.fst.val).trans (WithLp.norm_fst_le _ v.val)

private theorem memLp_precompose_dual_local {ι X Y : Type*} [MeasurableSpace ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (J : X →L[ℝ] Y) {d : ι → StrongDual ℝ Y} {μ : Measure ι} {q : ℝ≥0∞}
    (hd : MemLp d q μ) : MemLp (fun t => (d t).comp J) q μ :=
  ((ContinuousLinearMap.compL ℝ X Y ℝ).flip J).comp_memLp' hd

public theorem _root_.PParabolic.Coefficient.Internal.memLp_precompose_dual
    {ι X Y : Type*} [MeasurableSpace ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (J : X →L[ℝ] Y) {d : ι → StrongDual ℝ Y} {μ : Measure ι} {q : ℝ≥0∞}
    (hd : MemLp d q μ) : MemLp (fun t => (d t).comp J) q μ :=
  PParabolic.Coefficient.Internal.memLp_precompose_dual_local J hd

private theorem lateral_mixed_derivative {n : ℕ} (hn : 2 ≤ n) (p : Exponent) {D : Set (Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hp' : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) {a b : ℝ}
    (P : HPath D a b) (d : Time a b → DirichletDual hn p hD hDb)
    (hd : MemLp d p.dual.q (timeMeasure a b))
    (hder : FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p hD hDb hp' P d) :
    ∃ e : Time a b → StrongDual ℝ (MixedGraph p hD), MemLp e p.dual.q (timeMeasure a b) ∧
      HasDD2GraphDerivative p hD P e := by
  let J := mixedGraphToDirichlet hn p hD hDb
  have hJ (v : MixedGraph p hD) :
      FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp' (J v) =
        sourceMixedInclusion p hD v := by
    apply Lp.ext
    exact (DirichletSpace.toValueLp_ae hp' (J v)).trans v.property
  let e (t : Time a b) : StrongDual ℝ (MixedGraph p hD) := (d t).comp J
  refine ⟨e, memLp_precompose_dual_local J hd, ⟨?_⟩⟩
  intro v θ hθ hcθ hsθ
  simpa only [e, ContinuousLinearMap.comp_apply, hJ] using hder (J v) θ hθ hcθ hsθ

/-- Bind the literal zero trace and identified pivot to the mixed graph used in
the weighted boundary tests. -/
private theorem exists_lateral_energy_slab {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) {ν Λ : ℝ} (A : StructureOperator n)
    [IsPStructure p ν Λ A] {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (g u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (P : HPath D a b) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgc : HasCompactSupport g)
    (hu : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D a b) u G)
    (hzero : HasZeroLateralProfileOn p hD (Ioo a b) (u - g) (G - testSpatialGradient g))
    (hP : ∀ t : ClosedTime a b, IsIdentifiedSlice (u - g) P t) :
    ∃ W : LateralEnergySlab p hD a b,
      W.value = u - g ∧ W.gradient = G - testSpatialGradient g := by
  let hp' := (isEnergyExponent_iff n p).mp (hp.isEnergyExponent hn p)
  have he := dirichlet_full_energy p hD hDb hab hg hgc hu.1.rawEnergy hzero
  obtain ⟨d, hd, hder, _⟩ :=
    dirichlet_increment_derivative hn p (hp.isEnergyExponent hn p) (ν := ν) (Λ := Λ)
      A hD hDb hg hgc he.gradient_memLp hu P hP
  have hge := smooth_dirichlet_lift_energy p hD hDb.isCompact_closure (b := a) (c := b) g hg
  have hdiff : HasEnergyOn p D a b (u - g) (G - testSpatialGradient g) := by
    change HasEnergyOn p D a b (fun y => u y - g y) (fun y => G y - testSpatialGradient g y)
    simpa only [sub_eq_add_neg] using HasEnergyOn.Internal.add_raw hD hDb he
      (HasEnergyOn.Internal.neg_value_gradient (h := hge))
  obtain ⟨w, hw, hpv, hgw⟩ := lateral_mixed_profile_local hn p hD hDb hp' P hzero hP
  obtain ⟨e, hem, hder'⟩ := lateral_mixed_derivative hn p hD hDb hp' P d hd hder
  exact ⟨⟨u - g, G - testSpatialGradient g, P, w, e, hw, hem, hdiff, hder', hpv,
    Eventually.of_forall (fun t => hP (Time.toClosed t)), hgw⟩, rfl, rfl⟩

/-- In dimension at least two in the Wiener exponent range, an interior continuous representative of
a bounded solution with the prescribed smooth lift and zero-lateral difference has the lateral
limit of that lift on the cylinder over the bounded open Lipschitz base. -/
private theorem structural_lateral_of_continuous_representative {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p) (hReceivers : LateralReceivers p)
    (ν Λ : ℝ) (A : StructureOperator n) [hA : IsPStructure p ν Λ A]
    (D : Set (Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hDL : Analysis.HasLipschitzBoundary D) (a b : ℝ) (hab : a < b)
    (F u v : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) (P : HPath D a b)
    (hF : ∃ U : Set (Space n × ℝ), IsOpen U ∧ (closure D ×ˢ Icc a b) ⊆ U ∧
      ContDiffOn ℝ (⊤ : ℕ∞) F U)
    (M : ℝ) (hM : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D a b), |u z| ≤ M)
    (hu : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D a b) u G)
    (hlat : HasZeroLateralProfileOn p hD (Ioo a b) (u - F) (G - testSpatialGradient F))
    (hslice : ∀ τ : ClosedTime a b, IsIdentifiedSlice (u - F) P τ)
    (hvc : ContinuousOn v (spaceTimeCylinder D a b))
    (hvu : v =ᵐ[volume.restrict (spaceTimeCylinder D a b)] u) :
    ∀ ζ ∈ frontier D ×ˢ Ioo a b,
      Tendsto v (𝓝[spaceTimeCylinder D a b] ζ) (𝓝 (F ζ)) := by
  obtain ⟨U, hU, hfit, hFs⟩ := hF
  let L : Existence.Replacement.SmoothLifting D a b := ⟨F, U, hU, hfit, hFs⟩
  obtain ⟨g, hg, hgc, hloc⟩ :=
    Existence.Internal.Replacement.exists_compact_smooth_lifting_extension hDb L
  have hs (t : ℝ) (ht : t ∈ Icc a b) :
      ∀ᵐ x ∂spatialMeasure D, g (x,t) = F (x,t) ∧
        testSpatialGradient g (x,t) = testSpatialGradient F (x,t) := by
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    have hl : g =ᶠ[𝓝 (x,t)] F := hloc (x,t) ⟨subset_closure hx, ht⟩
    exact ⟨hl.eq_of_nhds, by unfold testSpatialGradient; rw [hl.fderiv_eq]⟩
  have hz : HasZeroLateralProfileOn p hD (Ioo a b) (u - g) (G - testSpatialGradient g) := by
    obtain ⟨w, hw, hrep⟩ := hlat
    refine ⟨w, hw, ?_⟩
    filter_upwards [hrep, ae_restrict_mem (measurableSet_Ioo (a := a) (b := b))] with t ht htI
    refine ⟨ht.1.trans ?_, ht.2.trans ?_⟩
    · exact (hs t (Ioo_subset_Icc_self htI)).mono fun x hx => by
        simp only [Pi.sub_apply, hx.1]
    · exact (hs t (Ioo_subset_Icc_self htI)).mono fun x hx => by
        simp only [Pi.sub_apply, hx.2]
  have hP (t : ClosedTime a b) : IsIdentifiedSlice (u - g) P t := by
    filter_upwards [hslice t, hs t.val t.property] with x hx hl
    simpa only [Pi.sub_apply, hl.1] using hx
  obtain ⟨W, hWv, hWg⟩ := exists_lateral_energy_slab hn p hp (ν := ν) (Λ := Λ)
    A hD hDb hab g u G P hg hgc hu hz hP
  have hev : g + W.value = u := by rw [hWv, add_comm, sub_add_cancel]
  have heg : testSpatialGradient g + W.gradient = G := by rw [hWg, add_comm, sub_add_cancel]
  have hsolution : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D a b)
      (g + W.value) (testSpatialGradient g + W.gradient) := by rwa [hev, heg]
  obtain ⟨hUpper, hLower⟩ := lateral_signed_collars (by omega : 1 ≤ n) p (ν := ν) (Λ := Λ)
    A hD hDb hab g hg W hsolution
  rw [hev] at hUpper hLower
  intro ζ hζ
  have heq : g ζ = F ζ :=
    (hloc ζ ⟨frontier_subset_closure hζ.1, Ioo_subset_Icc_self hζ.2⟩).eq_of_nhds
  rw [← heq]
  exact lateral_of_signed_extensions hn p hReceivers hA.ν_pos hA.Λ_pos A hD
    (metric_exterior_fraction_of_lipschitz hDL) u g v hvc hvu M hM hUpper hLower ζ hζ

private theorem degenerate_lateral_receiver (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) {ν Λ β : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ)
    (hβ : 0 < β) (hβ1 : β ≤ 1) : HasLateralReceiver n p ν Λ β := by
  obtain ⟨m, _, receive⟩ :=
    Coefficient.Internal.exists_forward_strict_band_receiver n hn p hp hν hΛ β hβ hβ1
  obtain ⟨k, S, hkEq, _, hk, hS, hreceive⟩ :=
    receive m le_rfl (1/2) (by norm_num)
  have hk₁ : k ≤ 1/2 := by
    rw [hkEq]
    exact div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
  refine ⟨S, 3*S/4, k/2, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_⟩
  intro U A _ u G hroom hu hnon hfrac
  exact hreceive U A u G ((Set.prod_mono subset_closure Ioo_subset_Icc_self).trans hroom) hu hnon hfrac

private theorem wiener_lateral_receivers (p : Exponent) : LateralReceivers p := by
  intro n hn ν Λ β hν hΛ hβ hβ₁
  rcases lt_trichotomy p.val 2 with h | h | h
  · exact singular_lateral_receiver n hn p h hν hΛ hβ hβ₁
  · exact quadratic_lateral_receiver n hn p h hν hΛ hβ hβ₁
  · exact degenerate_lateral_receiver n hn p h hν hΛ hβ hβ₁

public section

/-- Bounded homogeneous solutions in the Wiener range attain their smooth lateral
datum on a Lipschitz base. -/
theorem _root_.PParabolic.Coefficient.Internal.structural_lipschitz_lateral_continuity
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (A : StructureOperator n) [IsPStructure p ν Λ A]
    (D : Set (Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hDL : Analysis.HasLipschitzBoundary D) (a b : ℝ) (hab : a < b)
    (F u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) (P : HPath D a b)
    (hF : ∃ U : Set (Space n × ℝ), IsOpen U ∧ (closure D ×ˢ Icc a b) ⊆ U ∧
      ContDiffOn ℝ (⊤ : ℕ∞) F U)
    (M : ℝ) (hM : ∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D a b)), |u z| ≤ M)
    (hu : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D a b) u G)
    (hlat : HasZeroLateralProfileOn p hD (Ioo a b) (u - F) (G - testSpatialGradient F))
    (hslice : ∀ τ : ClosedTime a b, IsIdentifiedSlice (u - F) P τ) :
    ∃ v : Space n × ℝ → ℝ, v =ᵐ[volume.restrict (spaceTimeCylinder D a b)] u ∧
      ContinuousOn v (spaceTimeCylinder D a b) ∧
      ∀ ζ ∈ frontier D ×ˢ Ioo a b,
        Tendsto v (𝓝[spaceTimeCylinder D a b] ζ) (𝓝 (F ζ)) := by
  obtain ⟨_, _, _, _, _, hInterior⟩ := PParabolic.Coefficient.Internal.sourceFreeInteriorHolder
    hn p hp ν Λ (spaceTimeCylinder D a b) ∅ (hD.prod isOpen_Ioo)
    isCompact_empty (empty_subset _) M
  obtain ⟨v, hvc, hvu, _⟩ := hInterior A u ⟨G, hu⟩ hM
  exact ⟨v, hvu, hvc, structural_lateral_of_continuous_representative hn p hp
    (wiener_lateral_receivers p) ν Λ A D hD hDb hDL a b hab F u v G P hF M hM hu hlat hslice hvc hvu⟩

end

end SignedTruncation

end PParabolic.Coefficient.Internal
