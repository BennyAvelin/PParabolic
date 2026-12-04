/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.Analysis.SpatialLpMollification
public import PParabolic.FunctionSpaces.Sobolev.SupportedSmoothClasses
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletZeroExtension
import PParabolic.Analysis.SmoothApproximation.L1KernelEvaluation
import PParabolic.Analysis.SmoothCompactCutoff
import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.InteriorCutoffs
import PParabolic.FunctionSpaces.Sobolev.Multiplier.CutoffMap
import PParabolic.FunctionSpaces.Sobolev.Restriction.ZeroExtension
import PParabolic.FunctionSpaces.Sobolev.CompactSobolevZeroTrace
import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletDensity
import PParabolic.FunctionSpaces.ParabolicSobolev.SpatialSmoothingOperators
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.MetricSpace.Thickening

/-! Spatial mollification of smooth Dirichlet paths and interior localization. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open MeasureTheory Set Filter Function ContinuousLinearMap
open scoped ENNReal Topology ContDiff Convolution

namespace PParabolic.FunctionSpaces.DirichletSpace

private theorem tendsto_uniformly_on_compact_of_lipschitz
    {Y : Type*} [PseudoMetricSpace Y] {K : Set Y} (hK : IsCompact K)
    {L : ℝ} (hL : 0 ≤ L) (f : ℕ → Y → ℝ)
    (hlip : ∀ k x y, x ∈ K → y ∈ K → |f k x - f k y| ≤ L * dist x y)
    (hpoint : ∀ x ∈ K, Tendsto (fun k => f k x) atTop (𝓝 0)) :
    ∀ ε > 0, ∃ k₀, ∀ k ≥ k₀, ∀ x ∈ K, |f k x| < ε := by
  intro ε hε
  let δ : ℝ := ε / (4 * (L + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨s, hsK, hsfinite, hcover⟩ := hK.finite_cover_balls (e := δ) hδ
  classical
  have hcenters (x : Y) (hx : x ∈ K) : ∃ N, ∀ k ≥ N, |f k x| < ε / 2 := by
    have hevent : ∀ᶠ k : ℕ in atTop, dist (f k x) 0 < ε / 2 :=
      (hpoint x hx).eventually (Metric.ball_mem_nhds _ (half_pos hε))
    obtain ⟨N, hN⟩ := eventually_atTop.1 hevent
    refine ⟨N, fun k hk => ?_⟩
    simpa only [Real.dist_eq, sub_zero] using hN k hk
  let N : Y → ℕ := fun x => if hx : x ∈ K then Classical.choose (hcenters x hx) else 0
  have hN (x : Y) (hx : x ∈ K) : ∀ k ≥ N x, |f k x| < ε / 2 := by
    dsimp [N]
    rw [dif_pos hx]
    exact Classical.choose_spec (hcenters x hx)
  let k₀ : ℕ := hsfinite.toFinset.sup N
  refine ⟨k₀, fun k hk x hx => ?_⟩
  obtain ⟨c, hcs, hxc⟩ := Set.mem_iUnion₂.mp (hcover hx)
  have hcK : c ∈ K := hsK hcs
  have hNc : N c ≤ k₀ :=
    Finset.le_sup (s := hsfinite.toFinset) (f := N) (hsfinite.mem_toFinset.mpr hcs)
  have hcenter : |f k c| < ε / 2 := hN c hcK k (hNc.trans hk)
  have hnear : |f k x - f k c| ≤ L * δ := by
    refine (hlip k x c hx hcK).trans ?_
    exact mul_le_mul_of_nonneg_left (le_of_lt hxc) hL
  have hdecomp : f k x = f k c + (f k x - f k c) := by ring
  calc
    |f k x| = |f k c + (f k x - f k c)| := congrArg abs hdecomp
    _ ≤ |f k c| + |f k x - f k c| := by rw [hdecomp]; exact abs_add_le _ _
    _ < ε / 2 + L * δ := add_lt_add_of_lt_of_le hcenter hnear
    _ < ε := by
      have hfrac : L / (L + 1) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
      have hsmall : L * δ ≤ ε / 4 := by
        dsimp [δ]
        rw [show L * (ε / (4 * (L + 1))) = (ε / 4) * (L / (L + 1)) by field_simp]
        simpa using mul_le_mul_of_nonneg_left hfrac (show 0 ≤ ε / 4 by positivity)
      linarith

private theorem uniform_convergence_on_smooth_path
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℕ → E →L[ℝ] E) (M : E →L[ℝ] E)
    (hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, ‖T k - M‖ ≤ C)
    (hpoint : ∀ x, Tendsto (fun k => T k x) atTop (𝓝 (M x)))
    (a : ℝ → E) (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hac : HasCompactSupport a) :
    ∀ ε > 0, ∃ k₀, ∀ k ≥ k₀, ∀ t,
      ‖T k (a t) - M (a t)‖ +
        ‖T k (deriv a t) - M (deriv a t)‖ < ε := by
  obtain ⟨C, hC, hbound⟩ := hbound
  let f : ℕ → E → ℝ := fun k x => ‖(T k - M) x‖
  have hlip (k : ℕ) (x y : E) :
      |f k x - f k y| ≤ C * dist x y := by
    calc
      |f k x - f k y| ≤ ‖(T k - M) x - (T k - M) y‖ :=
        abs_norm_sub_norm_le _ _
      _ = ‖(T k - M) (x - y)‖ := by rw [map_sub]
      _ ≤ ‖T k - M‖ * ‖x - y‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ C * dist x y := by rw [dist_eq_norm]; exact mul_le_mul_of_nonneg_right (hbound k) (norm_nonneg _)
  have hpoint' (x : E) :
      Tendsto (fun k => ‖(T k - M) x‖) atTop (𝓝 0) := by
    have h := (tendsto_iff_norm_sub_tendsto_zero).1 (hpoint x)
    simpa only [sub_apply] using h
  have haderiv : ContDiff ℝ (⊤ : ℕ∞) (deriv a) := by
    have hh : ContDiff ℝ ((⊤ : ℕ∞) + 1) a := by simpa using ha
    exact hh.deriv'
  have hK₀ : IsCompact (Set.range a) := hac.isCompact_range ha.continuous
  have hK₁ : IsCompact (Set.range (deriv a)) :=
    hac.deriv.isCompact_range haderiv.continuous
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := tendsto_uniformly_on_compact_of_lipschitz hK₀
    hC f (fun k x y _ _ => hlip k x y)
    (fun x _ => hpoint' x) (ε / 2) (half_pos hε)
  obtain ⟨N₁, hN₁⟩ := tendsto_uniformly_on_compact_of_lipschitz hK₁
    hC f (fun k x y _ _ => hlip k x y)
    (fun x _ => hpoint' x) (ε / 2) (half_pos hε)
  refine ⟨max N₀ N₁, fun k hk t => ?_⟩
  have hk₀ : N₀ ≤ k := (le_max_left _ _).trans hk
  have hk₁ : N₁ ≤ k := (le_max_right _ _).trans hk
  have h₀ := hN₀ k hk₀ (a t) (Set.mem_range_self _)
  have h₁ := hN₁ k hk₁ (deriv a t) (Set.mem_range_self _)
  have h₀' : ‖(T k - M) (a t)‖ < ε / 2 := by
    simpa only [f, abs_of_nonneg (norm_nonneg _)] using h₀
  have h₁' : ‖(T k - M) (deriv a t)‖ < ε / 2 := by
    simpa only [f, abs_of_nonneg (norm_nonneg _)] using h₁
  have hsum : ‖(T k - M) (a t)‖ + ‖(T k - M) (deriv a t)‖ < ε := by linarith
  have hval : ‖T k (a t) - M (a t)‖ = ‖(T k - M) (a t)‖ := by
    rw [sub_apply]
  have hder : ‖T k (deriv a t) - M (deriv a t)‖ =
      ‖(T k - M) (deriv a t)‖ := by rw [sub_apply]
  rw [hval, hder]
  exact hsum

private theorem interior_localization_compl_nonempty {n : ℕ} (hn : 2 ≤ n)
    {D : Set (PParabolic.Space n)} (hb : Bornology.IsBounded D) :
    (Dᶜ).Nonempty := by
  classical
  by_contra h
  have hD : D = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro x
    by_contra hx
    exact h ⟨x, hx⟩
  have hbounded : Bornology.IsBounded (Set.univ : Set (PParabolic.Space n)) := by
    simpa [hD] using hb
  have : NeZero n := ⟨by omega⟩
  exact (NormedSpace.unbounded_univ ℝ (PParabolic.Space n)) hbounded

private theorem interior_localization_cutoff {n : ℕ} (hn : 2 ≤ n)
    {D H : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (hHc : IsCompact H) (hHD : H ⊆ D) :
    ∃ ρ : ℝ, 0 < ρ ∧
      ∃ θ : PParabolic.Space n → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ D ∧
        (∀ x, 0 ≤ θ x ∧ θ x ≤ 1) ∧
        (∀ x ∈ H, θ x = 1) ∧
        (∀ x ∈ H, ∀ y, dist x y ≤ ρ → θ y = 1) := by
  have hDc : (Dᶜ).Nonempty := interior_localization_compl_nonempty hn hDb
  have hdisj : Disjoint H Dᶜ := Set.disjoint_left.mpr fun x hx hxc => hxc (hHD hx)
  obtain ⟨r, hr, hsep⟩ := Metric.exists_pos_forall_lt_edist hHc hD.isClosed_compl hdisj
  let ε : ℝ := (r : ℝ) / 8
  have hε : 0 < ε := by dsimp [ε]; exact div_pos (NNReal.coe_pos.mpr hr) (by norm_num)
  obtain ⟨C, hC, hcut⟩ :=
    PParabolic.FunctionSpaces.Internal.BoundaryTrace.exists_quantitative_interior_cutoff n hn
  obtain ⟨θ, hθsmooth, hθcompact, hθsupport, hθrange, hθplateau, _, _⟩ :=
    hcut D hD hDb ε hε
  refine ⟨(r : ℝ) / 4, by positivity, θ, hθsmooth, hθcompact, hθsupport,
    hθrange, ?_, ?_⟩
  · intro x hx
    apply hθplateau x (hHD hx)
    have hdist : (r : ℝ) ≤ Metric.infDist x Dᶜ := by
      apply (Metric.le_infDist hDc).2
      intro y hy
      have hxy := hsep x hx y hy
      rw [edist_dist] at hxy
      have hxy' : ENNReal.ofReal (r : ℝ) ≤ ENNReal.ofReal (dist x y) := by
        simpa only [ENNReal.ofReal_coe_nnreal] using hxy.le
      exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).1 hxy'
    dsimp [ε]
    have hrpos : 0 < (r : ℝ) := NNReal.coe_pos.mpr hr
    linarith

  · intro x hx y hxy
    have hdist : 3 * (r : ℝ) / 4 ≤ Metric.infDist y Dᶜ := by
      apply (Metric.le_infDist hDc).2
      intro z hz
      have hyz := hsep x hx z hz
      rw [edist_dist] at hyz
      have htri : dist x z ≤ dist x y + dist y z := dist_triangle x y z
      have hzy : dist y z = dist z y := dist_comm y z
      have hxy' : dist x y ≤ (r : ℝ) / 4 := hxy
      have hsep'' : ENNReal.ofReal (r : ℝ) < ENNReal.ofReal (dist x z) := by
        simpa only [ENNReal.ofReal_coe_nnreal] using hyz
      have hsep' : (r : ℝ) < dist x z :=
        (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (NNReal.coe_nonneg _)).1 hsep''
      linarith
    have hyD : y ∈ D := by
      by_contra hyD
      have hyc : y ∈ Dᶜ := hyD
      have hz : Metric.infDist y Dᶜ = 0 := Metric.infDist_zero_of_mem hyc
      rw [hz] at hdist
      have hrpos : 0 < 3 * (r : ℝ) / 4 := by positivity
      exact (not_le_of_gt hrpos) hdist
    apply hθplateau y hyD
    dsimp [ε]
    have hrpos : 0 < (r : ℝ) := NNReal.coe_pos.mpr hr
    linarith


-- Uniformize a strongly convergent family of contractions on a compact set.
-- This is the operator form of the finite-net step.

section SpatialPathwise
variable {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
  {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)

local notation "X" => PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb
local notation "μD" => PParabolic.FunctionSpaces.spatialMeasure D
local notation "LOne" => Lp ℝ 1 (volume : Measure (PParabolic.Space n))
/-- Construct the literal common-radius spatial mollifications along a smooth
compactly supported path, with the actual time derivative and gradient-norm
convergence. -/
theorem exists_spatial_mollification_of_smooth_path
    (K : Set (PParabolic.Space n)) (hK : IsCompact K) (hKD : K ⊆ D)
    (a : ℝ → X) (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hac : HasCompactSupport a)
    (hzero : ∀ t, ∀ᵐ x ∂μD, x ∉ K → (a t).scalarLp x = 0)
    (hpos : ∀ t, 0 ≤ (a t).scalarLp) :
    ∃ δ : ℝ, 0 < δ ∧ Metric.cthickening δ K ⊆ D ∧
      ∃ r : ℕ → PParabolic.Analysis.Internal.SpatialLpMollification.Radius,
        Tendsto (fun k => (r k).val) atTop (𝓝 0) ∧
        (∀ k, (r k).val ≤ δ) ∧
        let q : ℕ → PParabolic.Space n → ℝ → ℝ := fun k x t =>
          PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r k)
            (D.indicator ((a t).scalarLp : PParabolic.Space n → ℝ)) x
        ∃ A : ℕ → ℝ → X,
          (∀ k, ContDiff ℝ (⊤ : ℕ∞) (A k)) ∧
          (∀ k, HasCompactSupport (A k)) ∧
          (∀ k, ContDiff ℝ (⊤ : ℕ∞)
            (fun z : PParabolic.Space n × ℝ => q k z.1 z.2)) ∧
          (∃ J : Set ℝ, IsCompact J ∧ ∀ k, tsupport (A k) ⊆ J) ∧
          (∃ C : Set (PParabolic.Space n × ℝ), IsCompact C ∧
            ∀ k, tsupport (fun z : PParabolic.Space n × ℝ => q k z.1 z.2) ⊆ C) ∧
          (∀ k, tsupport (fun z : PParabolic.Space n × ℝ => q k z.1 z.2) ⊆
            D ×ˢ (Set.univ : Set ℝ)) ∧
          (∀ k x t, 0 ≤ q k x t) ∧
          (∀ k t, (A k t).scalarLp =ᵐ[μD] fun x => q k x t) ∧
          (∀ k t, (A k t).gradientLp =ᵐ[μD]
            PParabolic.FunctionSpaces.smoothSpatialGradient (fun x => q k x t)) ∧
          (∀ ε > 0, ∃ k₀, ∀ k ≥ k₀, ∀ t,
            ‖A k t - a t‖ + ‖deriv (A k) t - deriv a t‖ < ε) := by
  classical
  obtain ⟨ψ, hψ, hcψ, hsψ, _hψrange, hψone_near⟩ :=
    PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hK hD hKD
  have hψone (x : PParabolic.Space n) (hx : x ∈ K) : ψ x = 1 := by
    have hlocal : ψ =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) :=
      hψone_near.filter_mono (nhds_le_nhdsSet hx)
    have hlim : Tendsto ψ (𝓝 x) (𝓝 1) := by
      exact (tendsto_const_nhds : Tendsto (fun _ : PParabolic.Space n => (1 : ℝ))
        (𝓝 x) (𝓝 1)).congr' hlocal.symm
    exact tendsto_nhds_unique hψ.continuous.continuousAt.tendsto hlim
  let M : X →L[ℝ] X :=
    (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffMultiplier hn hDb ψ
      (hψ.of_le (by norm_num)) hcψ hsψ).comp
      PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap
  have hMvalue (v : X) : (M v).scalarLp =ᵐ[μD]
      fun x => ψ x * v.scalarLp x := by
    have hcut := PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffElement_value_ae
      hn hDb ψ (hψ.of_le (by norm_num)) hcψ hsψ
      (PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap v)
    change (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffElement hn hDb ψ
      (hψ.of_le (by norm_num)) hcψ hsψ
      (PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap v)).scalarLp =ᵐ[μD]
      fun x => ψ x * v.scalarLp x at hcut
    change (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffElement hn hDb ψ
      (hψ.of_le (by norm_num)) hcψ hsψ
      (PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap v)).scalarLp =ᵐ[μD]
      fun x => ψ x * v.scalarLp x
    simpa only [PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_fst]
      using hcut
  have hMpath (t : ℝ) : M (a t) = a t := by
    apply PParabolic.FunctionSpaces.DirichletSpace.scalarLp_injective
    apply Lp.ext
    filter_upwards [hMvalue (a t), hzero t] with x hMx hzeroX
    by_cases hx : x ∈ K
    · rw [hMx, hψone x hx]
      simp
    · rw [hMx, hzeroX hx]
      simp
  obtain ⟨δ, hδ, hbuffer, r, hr, hrδ, S, hSvalue, hSgradient, hSsmooth,
      hSsupport, hSnonneg, hSstrong⟩ :=
    PParabolic.FunctionSpaces.DirichletSpace.exists_spatial_smoothing_slice_operator hn p hD hDb ψ hψ hcψ hsψ
  have hKsupport : K ⊆ tsupport ψ := by
    intro x hx
    apply subset_tsupport ψ
    change ψ x ≠ 0
    rw [hψone x hx]
    norm_num
  have hbufferK : Metric.cthickening δ K ⊆ D :=
    (Metric.cthickening_subset_of_subset δ hKsupport).trans hbuffer
  have hSsupportD (k : ℕ) (v : X) :
      tsupport (PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r k)
        (D.indicator ((M v).scalarLp : PParabolic.Space n → ℝ))) ⊆ D :=
    (hSsupport k v).trans hbuffer
  obtain ⟨T, hT, hTstrong, C, hC, hTbound⟩ :=
    PParabolic.FunctionSpaces.DirichletSpace.exists_uniformly_bounded_spatial_smoothing_operators hn p hD hDb M r S hSvalue hSsupportD hSstrong
  have hMderiv (t : ℝ) : M (deriv a t) = deriv a t := by
    have hfun : (fun s : ℝ => M (a s)) = a := funext hMpath
    have hconst : DifferentiableAt ℝ (fun _ : ℝ => M) t := differentiableAt_const M
    have hpath : DifferentiableAt ℝ a t := (ha.differentiable (by norm_num)) t
    have hcomp : deriv (fun s : ℝ => M (a s)) t = M (deriv a t) := by
      rw [deriv_clm_apply hconst hpath]
      simp
    have hderiv := congrArg (fun f : ℝ → X => deriv f t) hfun
    rw [hcomp] at hderiv
    exact hderiv
  let A : ℕ → ℝ → X := fun k t => T k (a t)
  have hAderiv (k : ℕ) (t : ℝ) : deriv (A k) t = T k (deriv a t) := by
    change deriv (fun s : ℝ => T k (a s)) t = T k (deriv a t)
    have hconst : DifferentiableAt ℝ (fun _ : ℝ => T k) t := differentiableAt_const (T k)
    have hpath : DifferentiableAt ℝ a t := (ha.differentiable (by norm_num)) t
    rw [deriv_clm_apply hconst hpath]
    simp
  have hAcontDiff (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (A k) := by
    change ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => T k (a t))
    exact (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : ℝ => T k)).clm_apply ha
  have hAtimeSupport (k : ℕ) : tsupport (A k) ⊆ tsupport a := by
    exact tsupport_comp_subset (map_zero (T k)) _
  have hAcompact (k : ℕ) : HasCompactSupport (A k) := by
    apply hac.of_isClosed_subset (isClosed_tsupport _)
    exact hAtimeSupport k
  let κ (k : ℕ) : PParabolic.Space n → ℝ :=
    PParabolic.Analysis.Internal.SpatialLpMollification.kernel n (r k)
  have hBexists (k : ℕ) : ∃ Bk : PParabolic.Space n → LOne →L[ℝ] ℝ,
      ∀ x u, Bk x u = ∫ y, u y • κ k (x - y) := by
    exact (PParabolic.FunctionSpaces.DirichletSpace.zeroExtend_injective_and_l1_smoothing_bounds hn p hD hDb).2.2
      (κ k) (PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_kernel n (r k)).continuous
      (PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel n (r k))
  choose B hB using hBexists
  let E : X →L[ℝ] LOne :=
    PParabolic.FunctionSpaces.DirichletSpace.zeroExtensionL1ContinuousLinearMap
  let u : ℝ → LOne := fun t => E (M (a t))
  have hucontDiff : ContDiff ℝ (⊤ : ℕ∞) u := by
    change ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => (E.comp M) (a t))
    exact (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : ℝ => E.comp M)).clm_apply ha
  let q : ℕ → PParabolic.Space n → ℝ → ℝ := fun k x t =>
    PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r k)
      (D.indicator ((a t).scalarLp : PParabolic.Space n → ℝ)) x
  have hinput (t : ℝ) : (u t : PParabolic.Space n → ℝ) =ᵐ[volume]
      D.indicator ((a t).scalarLp : PParabolic.Space n → ℝ) := by
    have hzeroExt := (M (a t)).toZeroExtensionL1_ae
    have hscalar : (M (a t)).scalarLp = (a t).scalarLp :=
      congrArg PParabolic.FunctionSpaces.DirichletSpace.scalarLp (hMpath t)
    have hscalarAE : (M (a t)).scalarLp =ᵐ[μD] (a t).scalarLp := Lp.ext_iff.mp hscalar
    have hindicator : D.indicator ((M (a t)).scalarLp : PParabolic.Space n → ℝ) =ᵐ[volume]
        D.indicator ((a t).scalarLp : PParabolic.Space n → ℝ) :=
      (ae_eq_restrict_iff_indicator_ae_eq hD.measurableSet).1 hscalarAE
    change ((M (a t)).toZeroExtensionL1 : PParabolic.Space n → ℝ) =ᵐ[volume]
      D.indicator ((a t).scalarLp : PParabolic.Space n → ℝ)
    exact hzeroExt.trans hindicator
  have hqformula (k : ℕ) (x : PParabolic.Space n) (t : ℝ) : q k x t = B k x (u t) := by
    have hconv : (κ k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (u t : PParabolic.Space n → ℝ)) =
        κ k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          (D.indicator ((a t).scalarLp : PParabolic.Space n → ℝ)) :=
      MeasureTheory.convolution_congr
      (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume) Filter.EventuallyEq.rfl (hinput t)
    calc
      q k x t = (κ k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          (D.indicator ((a t).scalarLp : PParabolic.Space n → ℝ))) x := rfl
      _ = (κ k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (u t)) x := by
            exact congrFun hconv.symm x
      _ = ∫ y, (u t) y • PParabolic.Analysis.Internal.SpatialLpMollification.kernel n (r k) (x - y) := by
          rw [MeasureTheory.convolution_eq_swap]
          simp [κ, ContinuousLinearMap.lsmul_apply, smul_eq_mul, mul_comm]
      _ = B k x (u t) := (hB k x (u t)).symm
  have hqeqM (k : ℕ) (t : ℝ) :
      (fun x => q k x t) =
        PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r k)
          (D.indicator ((M (a t)).scalarLp : PParabolic.Space n → ℝ)) := by
    funext x
    have hscalar := Lp.ext_iff.mp
      (congrArg PParabolic.FunctionSpaces.DirichletSpace.scalarLp (hMpath t))
    have hindicator : D.indicator ((M (a t)).scalarLp : PParabolic.Space n → ℝ) =ᵐ[volume]
        D.indicator ((a t).scalarLp : PParabolic.Space n → ℝ) :=
      (ae_eq_restrict_iff_indicator_ae_eq hD.measurableSet).1 hscalar
    have hconv :
        PParabolic.Analysis.Internal.SpatialLpMollification.kernel n (r k) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
            (D.indicator ((M (a t)).scalarLp : PParabolic.Space n → ℝ)) =
        PParabolic.Analysis.Internal.SpatialLpMollification.kernel n (r k) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
            (D.indicator ((a t).scalarLp : PParabolic.Space n → ℝ)) :=
      MeasureTheory.convolution_congr
        (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume) Filter.EventuallyEq.rfl hindicator
    change (PParabolic.Analysis.Internal.SpatialLpMollification.kernel n (r k) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (D.indicator ((a t).scalarLp : PParabolic.Space n → ℝ))) x = _
    exact congrFun hconv.symm x
  have hqspatialSupport (k : ℕ) (t : ℝ) : tsupport (fun x => q k x t) ⊆
      Metric.cthickening δ (tsupport ψ) := by
    rw [hqeqM k t]
    exact hSsupport k (a t)
  have hqtimeZero (k : ℕ) (x : PParabolic.Space n) (t : ℝ)
      (ht : t ∉ tsupport a) : q k x t = 0 := by
    have ha0 : a t = 0 := image_eq_zero_of_notMem_tsupport ht
    rw [hqformula k x t]
    change (B k x) (E (M (a t))) = 0
    rw [ha0]
    simp
  have hKernelDiff (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞)
      (κ k) := by
    exact PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_kernel n (r k)
  have hKernelCompact (k : ℕ) : HasCompactSupport
      (κ k) := by
    exact PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel n (r k)
  have hBdiff (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (B k) :=
    PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_l1_kernel_eval
      (κ k) (B k)
      (hKernelDiff k) (hKernelCompact k) (hB k)
  have hjoint (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞)
      (fun z : PParabolic.Space n × ℝ => B k z.1 (u z.2)) :=
    (hBdiff k).comp contDiff_fst |>.clm_apply (hucontDiff.comp contDiff_snd)
  have hqjoint (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞)
      (fun z : PParabolic.Space n × ℝ => q k z.1 z.2) := by
    have hEq : (fun z : PParabolic.Space n × ℝ => q k z.1 z.2) =
        (fun z => B k z.1 (u z.2)) := funext fun z => hqformula k z.1 z.2
    rw [hEq]
    exact hjoint k
  let J : Set ℝ := tsupport a
  have hJcompact : IsCompact J := hac.isCompact
  have hbufferCompact : IsCompact (Metric.cthickening δ (tsupport ψ)) := hcψ.cthickening
  let Cspacetime : Set (PParabolic.Space n × ℝ) :=
    Metric.cthickening δ (tsupport ψ) ×ˢ J
  have hCcompact : IsCompact Cspacetime := hbufferCompact.prod hJcompact
  have hqSupport (k : ℕ) :
      tsupport (fun z : PParabolic.Space n × ℝ => q k z.1 z.2) ⊆ Cspacetime := by
    change closure (Function.support (fun z : PParabolic.Space n × ℝ => q k z.1 z.2)) ⊆ Cspacetime
    apply closure_minimal _ hCcompact.isClosed
    intro z hz
    change q k z.1 z.2 ≠ 0 at hz
    have hx : z.1 ∈ Metric.cthickening δ (tsupport ψ) := by
      by_contra hx
      have hx' : z.1 ∈ tsupport (fun x => q k x z.2) :=
        subset_closure (by change q k z.1 z.2 ≠ 0; exact hz)
      exact hx (hqspatialSupport k z.2 hx')
    have ht : z.2 ∈ J := by
      by_contra ht
      exact hz (hqtimeZero k z.1 z.2 ht)
    exact ⟨hx, ht⟩
  have hCinside : Cspacetime ⊆ D ×ˢ (Set.univ : Set ℝ) := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    exact ⟨hbuffer hx, Set.mem_univ t⟩
  have hAerror := uniform_convergence_on_smooth_path T M
    ⟨C, hC, hTbound⟩ hTstrong a ha hac
  refine ⟨δ, hδ, hbufferK, r, hr, hrδ, ?_⟩
  refine ⟨A, hAcontDiff, hAcompact, hqjoint, ⟨J, hJcompact, hAtimeSupport⟩,
    ⟨Cspacetime, hCcompact, hqSupport⟩, fun k => (hqSupport k).trans hCinside,
    ?_, ?_, ?_, ?_⟩
  · intro k x t
    have hposM : 0 ≤ (M (a t)).scalarLp := by rw [hMpath t]; exact hpos t
    have h := hSnonneg k (a t) hposM x
    rw [hMpath t] at h
    change 0 ≤ PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r k)
      (D.indicator ((a t).scalarLp : PParabolic.Space n → ℝ)) x
    exact h
  · intro k t
    have hval : (A k t).scalarLp =ᵐ[μD]
        PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r k)
          (D.indicator ((M (a t)).scalarLp : PParabolic.Space n → ℝ)) := by
      change (T k (a t)).scalarLp =ᵐ[μD] _
      rw [hT k (a t)]
      exact hSvalue k (a t)
    exact hval.trans
      (Eventually.of_forall fun x => (congrFun (hqeqM k t) x).symm)
  · intro k t
    have hgrad : (A k t).gradientLp =ᵐ[μD]
        PParabolic.FunctionSpaces.smoothSpatialGradient
          (PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r k)
            (D.indicator ((M (a t)).scalarLp : PParabolic.Space n → ℝ))) := by
      change (T k (a t)).gradientLp =ᵐ[μD] _
      rw [hT k (a t)]
      exact hSgradient k (a t)
    have hfun : (fun x => q k x t) =
        PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r k)
          (D.indicator ((M (a t)).scalarLp : PParabolic.Space n → ℝ)) := hqeqM k t
    rw [hfun]
    exact hgrad
  · intro ε hε
    obtain ⟨k₀, hk₀⟩ := hAerror ε hε
    refine ⟨k₀, fun k hk t => ?_⟩
    have hval : ‖A k t - a t‖ = ‖T k (a t) - M (a t)‖ := by
      change ‖T k (a t) - a t‖ = _
      rw [hMpath t]
    have hder : ‖deriv (A k) t - deriv a t‖ =
        ‖T k (deriv a t) - M (deriv a t)‖ := by
      rw [hAderiv k t, hMderiv t]
    rw [hval, hder]
    exact hk₀ k hk t
end SpatialPathwise

/-- Construct an interior
cutoff from compact containment and split a smooth nonnegative Dirichlet path
into its localized and complementary pieces. The complementary path remains
smooth, compactly supported in time, and nonnegative in the actual value
class. -/
theorem exists_localized_path_with_prescribed_core
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    {D H : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (hHc : IsCompact H) (hHD : H ⊆ D)
    (f : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f)
    (hfn : ∀ t, 0 ≤ PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
      (PParabolic.old_energy_exponent_bridge hn hp2) (f t)) :
    ∃ ρ : ℝ, 0 < ρ ∧
      ∃ θ : PParabolic.Space n → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ D ∧
        (∀ x, 0 ≤ θ x ∧ θ x ≤ 1) ∧
        (∀ x ∈ H, θ x = 1) ∧
        (∀ x ∈ H, ∀ y, dist x y ≤ ρ → θ y = 1) ∧
      ∃ g : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb,
          (∀ t, (g t).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            fun x => (1 - θ x) * (f t).scalarLp x) ∧
          ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧
          (∀ t, 0 ≤ PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
            (PParabolic.old_energy_exponent_bridge hn hp2) (g t)) := by
  classical
  obtain ⟨ρ, hρ, θ, hθsmooth, hθcompact, hθsupport, hθrange, hθone, hθnear⟩ :=
    interior_localization_cutoff hn hD hDb hHc hHD
  let henergy : PParabolic.IsEnergyExponent n p :=
    (PParabolic.isEnergyExponent_iff n p).2 (by
      have hnreal : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hratio : 2 * (n : ℝ) / ((n : ℝ) + 2) < 2 := by
        apply (div_lt_iff₀ (by linarith)).2
        nlinarith
      exact hratio.trans hp2)
  have hθC1 : ContDiff ℝ 1 θ := hθsmooth.of_le (by norm_num)
  let lift : PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb →L[ℝ]
      PParabolic.Sobolev p hD :=
    (PParabolic.FunctionSpaces.ZeroTraceClass.toSobolev p hD).toContinuousLinearMap.comp
      (PParabolic.FunctionSpaces.DirichletSpace.classContinuousLinearEquiv
        (hn := hn) (p := p) (ho := hD) (hb := hDb)).toContinuousLinearMap
  let T : PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb →L[ℝ]
      PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb :=
    (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffMultiplier hn hDb θ
      hθC1 hθcompact hθsupport).comp lift
  let g : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb := fun t => f t - T (f t)
  refine ⟨ρ, hρ, θ, hθsmooth, hθcompact, hθsupport, hθrange, hθone, hθnear,
    g, ?_, ?_, ?_, ?_⟩
  · intro t
    have hcut := PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffElement_value_ae
      hn hDb θ hθC1 hθcompact hθsupport (lift (f t))
    have hscalarT : (T (f t)).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => θ x * (f t).scalarLp x := by
      convert hcut using 1 <;> rfl
    have hgscalar : (g t).scalarLp = (f t).scalarLp - (T (f t)).scalarLp := by
      simp [g, PParabolic.FunctionSpaces.DirichletSpace.scalarLp_sub]
    rw [hgscalar]
    filter_upwards [Lp.coeFn_sub (f t).scalarLp (T (f t)).scalarLp,
      hscalarT] with x hsub hT
    rw [hsub]
    change (f t).scalarLp x - (T (f t)).scalarLp x =
      (1 - θ x) * (f t).scalarLp x
    rw [hT]
    ring
  · exact (contDiff_const : ContDiff ℝ (⊤ : ℕ∞)
      (fun _ : ℝ => (ContinuousLinearMap.id ℝ
        (PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb)) - T)).clm_apply hf
  · have hTf : HasCompactSupport (fun t => T (f t)) := by
      apply hfc.of_isClosed_subset (isClosed_tsupport _)
      exact tsupport_comp_subset (map_zero T) _
    exact hfc.sub hTf
  · intro t
    have hθae : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        0 ≤ θ x * (f t).scalarLp x ∧ θ x * (f t).scalarLp x ≤ (f t).scalarLp x := by
      have hfn' : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
          0 ≤ (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
            (PParabolic.old_energy_exponent_bridge hn hp2) (f t)) x :=
        (Lp.coeFn_nonneg _).2 (hfn t)
      filter_upwards [PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae henergy (f t),
        hfn'] with x hx hfx
      rw [← hx]
      exact ⟨mul_nonneg (hθrange x).1 hfx,
        (mul_le_of_le_one_left hfx (hθrange x).2)⟩
    have hscalarPos : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        0 ≤ (g t).scalarLp x := by
      have hgscalar : (g t).scalarLp = (f t).scalarLp - (T (f t)).scalarLp := by
        simp [g, PParabolic.FunctionSpaces.DirichletSpace.scalarLp_sub]
      have hcut := PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffElement_value_ae
        hn hDb θ hθC1 hθcompact hθsupport (lift (f t))
      have hscalarT : (T (f t)).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          fun x => θ x * (f t).scalarLp x := by
        convert hcut using 1 <;> rfl
      rw [hgscalar]
      filter_upwards [Lp.coeFn_sub (f t).scalarLp (T (f t)).scalarLp,
        hscalarT, hθae] with x hsub hT hpos
      rw [hsub]
      change 0 ≤ (f t).scalarLp x - (T (f t)).scalarLp x
      rw [hT]
      exact sub_nonneg.mpr hpos.2
    have hvaluePos : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        0 ≤ (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
          (PParabolic.old_energy_exponent_bridge hn hp2) (g t)) x := by
      filter_upwards [PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae henergy (g t),
        hscalarPos] with x hx hp
      rw [hx]
      exact hp
    exact (Lp.coeFn_nonneg _).1 hvaluePos

/-- Retains the cutoff split and supplies one literal pathwise spatial-mollification
family for its localized part, with the actual time derivative estimate. -/
theorem exists_localized_path_with_spatial_mollification
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    {D H : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (hHc : IsCompact H) (hHD : H ⊆ D)
    (f : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f)
    (hfn : ∀ t, 0 ≤ PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
      (PParabolic.old_energy_exponent_bridge hn hp2) (f t)) :
    ∃ ρ : ℝ, 0 < ρ ∧
      ∃ θ : PParabolic.Space n → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ D ∧
        (∀ x, 0 ≤ θ x ∧ θ x ≤ 1) ∧
        (∀ x ∈ H, θ x = 1) ∧
        (∀ x ∈ H, ∀ y, dist x y ≤ ρ → θ y = 1) ∧
      ∃ g : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb,
        (∀ t, (g t).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          fun x => (1 - θ x) * (f t).scalarLp x) ∧
        ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧
        (∀ t, 0 ≤ PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
          (PParabolic.old_energy_exponent_bridge hn hp2) (g t)) ∧
        ∃ δ : ℝ, 0 < δ ∧ Metric.cthickening δ (tsupport θ) ⊆ D ∧
          ∃ r : ℕ → PParabolic.Analysis.Internal.SpatialLpMollification.Radius,
            Tendsto (fun k => (r k).val) atTop (𝓝 0) ∧
            (∀ k, (r k).val ≤ δ) ∧
            let q : ℕ → PParabolic.Space n → ℝ → ℝ := fun k x t =>
              PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r k)
                (D.indicator (((f t - g t).scalarLp : PParabolic.Space n → ℝ))) x
            ∃ A : ℕ → ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb,
              (∀ k, ContDiff ℝ (⊤ : ℕ∞) (A k)) ∧
              (∀ k, HasCompactSupport (A k)) ∧
              (∀ k, ContDiff ℝ (⊤ : ℕ∞)
                (fun z : PParabolic.Space n × ℝ => q k z.1 z.2)) ∧
              (∃ J : Set ℝ, IsCompact J ∧ ∀ k, tsupport (A k) ⊆ J) ∧
              (∃ C : Set (PParabolic.Space n × ℝ), IsCompact C ∧
                ∀ k, tsupport (fun z : PParabolic.Space n × ℝ => q k z.1 z.2) ⊆ C) ∧
              (∀ k, tsupport (fun z : PParabolic.Space n × ℝ => q k z.1 z.2) ⊆
                D ×ˢ (Set.univ : Set ℝ)) ∧
              (∀ k x t, 0 ≤ q k x t) ∧
              (∀ k t, (A k t).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
                fun x => q k x t) ∧
              (∀ k t, (A k t).gradientLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
                PParabolic.FunctionSpaces.smoothSpatialGradient (fun x => q k x t)) ∧
              (∀ ε > 0, ∃ k₀, ∀ k ≥ k₀, ∀ t,
                ‖A k t - (f t - g t)‖ +
                  ‖deriv (A k) t - deriv (fun s : ℝ => f s - g s) t‖ < ε) := by
  classical
  let henergy : PParabolic.IsEnergyExponent n p :=
    (PParabolic.isEnergyExponent_iff n p).2 (by
      have hnreal : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hratio : 2 * (n : ℝ) / ((n : ℝ) + 2) < 2 := by
        apply (div_lt_iff₀ (by linarith)).2
        nlinarith
      exact hratio.trans hp2)
  obtain ⟨ρ, hρ, θ, hθsmooth, hθcompact, hθsupport, hθrange, hθone, hθnear,
      g, hgscalar, hgsmooth, hgcompact, hgnonneg⟩ :=
    exists_localized_path_with_prescribed_core hn p hp2 hD hDb hHc hHD
      f hf hfc hfn
  let a : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb :=
    fun t => f t - g t
  have hascalar (t : ℝ) : (a t).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => θ x * (f t).scalarLp x := by
    have haeq : (a t).scalarLp = (f t).scalarLp - (g t).scalarLp := by
      simp [a, PParabolic.FunctionSpaces.DirichletSpace.scalarLp_sub]
    rw [haeq]
    filter_upwards [Lp.coeFn_sub (f t).scalarLp (g t).scalarLp, hgscalar t]
      with x hsub hgx
    rw [hsub]
    change (f t).scalarLp x - (g t).scalarLp x = θ x * (f t).scalarLp x
    rw [hgx]
    ring
  have hacontDiff : ContDiff ℝ (⊤ : ℕ∞) a := by
    change ContDiff ℝ (⊤ : ℕ∞) (fun t => f t - g t)
    exact hf.sub hgsmooth
  have hacompact : HasCompactSupport a := hfc.sub hgcompact
  have hazero : ∀ t, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      x ∉ tsupport θ → (a t).scalarLp x = 0 := by
    intro t
    filter_upwards [hascalar t] with x hx hxθ
    rw [hx, image_eq_zero_of_notMem_tsupport hxθ]
    simp
  have hapos : ∀ t, 0 ≤ (a t).scalarLp := by
    intro t
    have hfval : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        0 ≤ (f t).scalarLp x := by
      have hfvalue : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
          0 ≤ (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
            (PParabolic.old_energy_exponent_bridge hn hp2) (f t)) x :=
        (Lp.coeFn_nonneg _).2 (hfn t)
      filter_upwards [PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae henergy (f t),
        hfvalue] with x hx hfx
      rw [← hx]
      exact hfx
    apply (Lp.coeFn_nonneg _).1
    filter_upwards [hascalar t, hfval] with x hax hfx
    rw [hax]
    exact mul_nonneg (hθrange x).1 hfx
  obtain ⟨δ, hδ, hbuffer, r, hr, hrδ, A, hAcontDiff, hAcompact, hqcontDiff,
      hJ, hC, hqD, hqnonneg, hAvalue, hAgradient, hAerror⟩ :=
    exists_spatial_mollification_of_smooth_path hn p hD hDb
      (tsupport θ) hθcompact hθsupport a hacontDiff hacompact hazero hapos
  refine ⟨ρ, hρ, θ, hθsmooth, hθcompact, hθsupport, hθrange, hθone, hθnear,
    g, hgscalar, hgsmooth, hgcompact, hgnonneg, δ, hδ, hbuffer, r, hr, hrδ, ?_⟩
  exact ⟨A, hAcontDiff, hAcompact, hqcontDiff, hJ, hC, hqD, hqnonneg,
    hAvalue, hAgradient, hAerror⟩

end PParabolic.FunctionSpaces.DirichletSpace

end
