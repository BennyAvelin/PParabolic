/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.FunctionSpaces.TimeDependent.StepProfiles
public import PParabolic.FunctionSpaces.TimeDependent.TimeAverageApproximation
import PParabolic.FunctionSpaces.TimeDependent.AffineTimeDerivative
public import PParabolic.Existence.Rothe.Variational.EulerApproximationBounds
public import PParabolic.Analysis.ConjugateExponent
public import Mathlib.Analysis.Normed.Module.DoubleDual
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.WeakAverages
import PParabolic.FunctionSpaces.TimeDependent.StrongTimeAveraging
import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.TimeReflexivity
import PParabolic.FunctionSpaces.TimeDependent.DistributionalWeakLimit
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet


/-! Weak limits for Euler paths. -/

@[expose] public section

noncomputable section
open MeasureTheory Filter Wiener Wiener.Evolution Wiener.Replacement Wiener.Replacement
open scoped ENNReal Topology

namespace Wiener.Resolutivity.Dirichlet
universe u

/-- The source uniform-cell average on the literal interval, represented in its
original Bochner `Lp` space. The index `N` uses the source partition into `N+1`
cells, matching the Euler-knot indexing. -/
public noncomputable def _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceUniformCellAverageLp
    {a b : ℝ} (hab : a < b) {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (r : ℝ≥0∞) (N : ℕ) (f : Lp Y r (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :
    Lp Y r (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
  (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.succ_pos N)
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab (Nat.succ_pos N) (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => f t)) r).toLp
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos N)
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab (Nat.succ_pos N) (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => f t)))

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakSourceAverageTendsto {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (p : PParabolic.Exponent) {a b : ℝ} (hab : a < b)
    (q : Lp Y p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :
    Tendsto (fun N => PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceUniformCellAverageLp hab p.q N q) atTop (𝓝 q) := by
  obtain ⟨hQ, hlim⟩ := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_uniform_time_average_strong p hab
    (fun N => N + 1) (fun N => Nat.succ_pos N) (PParabolic.Existence.Internal.Evolution.tendsto_uniformStep_succ a b)
    (fun t => q t) (Lp.memLp q)
  simpa only [PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceUniformCellAverageLp, PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile, Lp.toLp_coeFn] using hlim

private theorem dd12WeakAverageProfileCongr {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {a b : ℝ} (hab : a < b) {K : ℕ} (hK : 0 < K)
    (f g : PParabolic.FunctionSpaces.Evolution.Time a b → Y) (hfg : f =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b] g) :
    PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hab hK f = PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hab hK g := by
  funext t
  unfold PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage
  congr 1
  apply integral_congr_ae
  exact hfg.filter_mono (ae_mono Measure.restrict_le_self)

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakLpSlopeIdentity {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (p : PParabolic.Exponent) {a b : ℝ} (hab : a < b) (N : ℕ)
    (q : Lp Y p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) (f d r : PParabolic.FunctionSpaces.Evolution.Time a b → Y)
    (hq : (fun t => q t) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b] f)
    (hd : MemLp d p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) (hr : MemLp r p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hs : ∀ t, d t = PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hab (Nat.succ_pos N) f t - r t) :
    hd.toLp d = PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceUniformCellAverageLp hab p.q N q - hr.toLp r := by
  have ha : PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hab (Nat.succ_pos N) (fun t => q t) =
      PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hab (Nat.succ_pos N) f :=
    Wiener.Resolutivity.Dirichlet.dd12WeakAverageProfileCongr hab (Nat.succ_pos N) (fun t => q t) f hq
  have havg : (PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceUniformCellAverageLp hab p.q N q : PParabolic.FunctionSpaces.Evolution.Time a b → Y) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b]
      PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hab (Nat.succ_pos N) (fun t => q t) := by
    exact (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.succ_pos N)
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab (Nat.succ_pos N) (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => q t)) p.q).coeFn_toLp
  apply Lp.ext
  filter_upwards [hd.coeFn_toLp, hr.coeFn_toLp, havg,
    Lp.coeFn_sub (PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceUniformCellAverageLp hab p.q N q) (hr.toLp r)] with t hdt hrt hat hsub
  rw [hdt, hsub]
  change d t = PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceUniformCellAverageLp hab p.q N q t - hr.toLp r t
  rw [hat, hrt, ha]
  exact hs t

private theorem dd12_dual_reflexive {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)) :
    Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (StrongDual ℝ X)) := by
  intro F
  let f : StrongDual ℝ X := F.comp (NormedSpace.inclusionInDoubleDual ℝ X)
  refine ⟨f, ?_⟩
  ext G
  obtain ⟨x, hx⟩ := hX G
  change G f = F G
  calc
    G f = (NormedSpace.inclusionInDoubleDual ℝ X x) f := by rw [← hx]
    _ = F (NormedSpace.inclusionInDoubleDual ℝ X x) := by
      change f x = F (NormedSpace.inclusionInDoubleDual ℝ X x)
      rfl
    _ = F G := congrArg F hx

private theorem dd12_four_weak_limits
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {a b : ℝ} (hab : a < b) (p : PParabolic.Exponent)
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (barU hatU : ℕ → Lp X p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (dN bN : ℕ → Lp (StrongDual ℝ X) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hbar : ∃ C : ℝ, ∀ N, ‖barU N‖ ≤ C)
    (hhat : ∃ C : ℝ, ∀ N, ‖hatU N‖ ≤ C)
    (hd : ∃ C : ℝ, ∀ N, ‖dN N‖ ≤ C)
    (hb : ∃ C : ℝ, ∀ N, ‖bN N‖ ≤ C) :
    ∃ u uhat : Lp X p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b),
      ∃ d bLim : Lp (StrongDual ℝ X) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b),
        ∃ σ : ℕ → ℕ,
      StrictMono σ ∧
      (∀ L : StrongDual ℝ (Lp X p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
        Tendsto (fun k => L (barU (σ k))) atTop (𝓝 (L u))) ∧
      (∀ L : StrongDual ℝ (Lp X p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
        Tendsto (fun k => L (hatU (σ k))) atTop (𝓝 (L uhat))) ∧
      (∀ L : StrongDual ℝ
          (Lp (StrongDual ℝ X) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
        Tendsto (fun k => L (dN (σ k))) atTop (𝓝 (L d))) ∧
      (∀ L : StrongDual ℝ
          (Lp (StrongDual ℝ X) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
        Tendsto (fun k => L (bN (σ k))) atTop (𝓝 (L bLim))) := by
  obtain ⟨u, σ₁, hσ₁, _, hu, _⟩ :=
    PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_time_bochner_weak_subsequence
      hab p hX barU hbar
  obtain ⟨uhat, σ₂, hσ₂, _, hhatweak, _⟩ :=
    PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_time_bochner_weak_subsequence
      hab p hX (fun k => hatU (σ₁ k)) ⟨hhat.choose, fun k => hhat.choose_spec (σ₁ k)⟩
  let σ₁₂ := σ₁ ∘ σ₂
  have hσ₁₂ : StrictMono σ₁₂ := hσ₁.comp hσ₂
  have hu12 : ∀ L : StrongDual ℝ (Lp X p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
      Tendsto (fun k => L (barU (σ₁₂ k))) atTop (𝓝 (L u)) := by
    intro L
    exact (hu L).comp hσ₂.tendsto_atTop
  have hhat12 : ∀ L : StrongDual ℝ (Lp X p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
      Tendsto (fun k => L (hatU (σ₁₂ k))) atTop (𝓝 (L uhat)) := hhatweak
  let hXdual := dd12_dual_reflexive hX
  obtain ⟨d, σ₃, hσ₃, _, hdweak, _⟩ :=
    PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_time_bochner_weak_subsequence
      hab p.dual hXdual (fun k => dN (σ₁₂ k)) ⟨hd.choose, fun k => hd.choose_spec (σ₁₂ k)⟩
  let σ₁₂₃ := σ₁₂ ∘ σ₃
  have hσ₁₂₃ : StrictMono σ₁₂₃ := hσ₁₂.comp hσ₃
  have hu123 : ∀ L : StrongDual ℝ (Lp X p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
      Tendsto (fun k => L (barU (σ₁₂₃ k))) atTop (𝓝 (L u)) := by
    intro L
    exact (hu12 L).comp hσ₃.tendsto_atTop
  have hhat123 : ∀ L : StrongDual ℝ (Lp X p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
      Tendsto (fun k => L (hatU (σ₁₂₃ k))) atTop (𝓝 (L uhat)) := by
    intro L
    exact (hhat12 L).comp hσ₃.tendsto_atTop
  have hd123 : ∀ L : StrongDual ℝ
      (Lp (StrongDual ℝ X) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
      Tendsto (fun k => L (dN (σ₁₂₃ k))) atTop (𝓝 (L d)) := by
    intro L
    exact hdweak L
  obtain ⟨bLim, σ₄, hσ₄, _, hbweak, _⟩ :=
    PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_time_bochner_weak_subsequence
      hab p.dual hXdual (fun k => bN (σ₁₂₃ k)) ⟨hb.choose, fun k => hb.choose_spec (σ₁₂₃ k)⟩
  let σ := σ₁₂₃ ∘ σ₄
  have hσ : StrictMono σ := hσ₁₂₃.comp hσ₄
  refine ⟨u, uhat, d, bLim, σ, hσ, ?_, ?_, ?_, ?_⟩
  · intro L
    exact (hu123 L).comp hσ₄.tendsto_atTop
  · intro L
    exact (hhat123 L).comp hσ₄.tendsto_atTop
  · intro L
    exact (hd123 L).comp hσ₄.tendsto_atTop
  · exact hbweak

private theorem dd12_identify_limits_of_l2_gap
    {α X H : Type*} [MeasurableSpace α]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (p : PParabolic.Exponent) [hconj : ENNReal.HolderConjugate p.q p.dual.q]
    (μ : Measure α) [IsFiniteMeasure μ]
    (j : X →L[ℝ] H) (hj : Function.Injective j)
    (barU hatU : ℕ → Lp X p.q μ) (u uhat : Lp X p.q μ)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (hbar : ∀ L : StrongDual ℝ (Lp X p.q μ),
      Tendsto (fun k => L (barU (σ k))) atTop (𝓝 (L u)))
    (hhat : ∀ L : StrongDual ℝ (Lp X p.q μ),
      Tendsto (fun k => L (hatU (σ k))) atTop (𝓝 (L uhat)))
    (gap : ℕ → Lp H 2 μ)
    (hgaprep : ∀ N, gap N =ᵐ[μ] fun t => j (hatU N t - barU N t))
    (hgap : Tendsto gap atTop (𝓝 0)) :
    uhat = u := by
  let jLp : Lp X p.q μ →L[ℝ] Lp H p.q μ := j.compLpL p.q μ
  let w : Lp H p.q μ := jLp uhat - jLp u
  let normalize : H → H := fun x => ((max (1 : ℝ) ‖x‖)⁻¹) • x
  have hdenpos (x : H) : 0 < max (1 : ℝ) ‖x‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hnorm_le (x : H) : ‖normalize x‖ ≤ 1 := by
    have hnorm : ‖normalize x‖ = (max (1 : ℝ) ‖x‖)⁻¹ * ‖x‖ := by
      simp [normalize, norm_smul]
    rw [hnorm]
    calc
      (max (1 : ℝ) ‖x‖)⁻¹ * ‖x‖ = ‖x‖ / max (1 : ℝ) ‖x‖ := by rw [div_eq_mul_inv, mul_comm]
      _ ≤ 1 := (div_le_one₀ (hdenpos x)).2 (le_max_right 1 ‖x‖)
  have hnormalize_cont : Continuous normalize := by
    have hd : Continuous (fun x : H => max (1 : ℝ) ‖x‖) := continuous_const.max continuous_norm
    have hi : Continuous (fun x : H => (max (1 : ℝ) ‖x‖)⁻¹) :=
      hd.inv₀ (fun x => (hdenpos x).ne')
    exact hi.smul continuous_id
  let test : α → H := fun t => normalize (w t)
  have htestAEM : AEStronglyMeasurable test μ :=
    hnormalize_cont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable w)
  have htestBound : ∀ᵐ t ∂μ, ‖test t‖ ≤ 1 := Eventually.of_forall fun t => hnorm_le (w t)
  have htestDual : MemLp test p.dual.q μ := MemLp.of_bound htestAEM 1 htestBound
  have htestTwo : MemLp test 2 μ := MemLp.of_bound htestAEM 1 htestBound
  let ψ : Lp H p.dual.q μ := htestDual.toLp test
  let ψ₂ : Lp H 2 μ := htestTwo.toLp test
  let bil : H →L[ℝ] H →L[ℝ] ℝ := (isBoundedBilinearMap_inner (𝕜 := ℝ)).toContinuousLinearMap
  let pairQ : Lp H p.q μ →L[ℝ] Lp H p.dual.q μ →L[ℝ] ℝ :=
    ContinuousLinearMap.lpPairing μ p.q p.dual.q bil
  let pair₂ : Lp H 2 μ →L[ℝ] Lp H 2 μ →L[ℝ] ℝ :=
    ContinuousLinearMap.lpPairing μ 2 2 bil
  let obs : Lp X p.q μ →L[ℝ] ℝ := (pairQ.flip ψ).comp jLp
  have hweak : Tendsto (fun k => obs (hatU (σ k) - barU (σ k))) atTop (𝓝 (pairQ w ψ)) := by
    have h₁ := hhat obs
    have h₂ := hbar obs
    have hsub := h₁.sub h₂
    have hseq : (fun k => obs (hatU (σ k) - barU (σ k))) =
        (fun k => obs (hatU (σ k)) - obs (barU (σ k))) := by
      funext k
      exact map_sub obs _ _
    have hlim : pairQ w ψ = obs uhat - obs u := by
      change (pairQ.flip ψ) (jLp uhat - jLp u) =
        (pairQ.flip ψ) (jLp uhat) - (pairQ.flip ψ) (jLp u)
      rw [map_sub]
    rw [hseq, hlim]
    exact hsub
  have hpaired (N : ℕ) : obs (hatU N - barU N) = pair₂ (gap N) ψ₂ := by
    change pairQ (jLp (hatU N - barU N)) ψ = pair₂ (gap N) ψ₂
    change (ContinuousLinearMap.lpPairing μ p.q p.dual.q bil)
        (jLp (hatU N - barU N)) ψ =
      (ContinuousLinearMap.lpPairing μ 2 2 bil) (gap N) ψ₂
    rw [ContinuousLinearMap.lpPairing_eq_integral,
      ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [hgaprep N,
      ContinuousLinearMap.coeFn_compLpL j (hatU N - barU N),
      htestDual.coeFn_toLp, htestTwo.coeFn_toLp,
      Lp.coeFn_sub (hatU N) (barU N)] with t hgap htmap hψ hψ₂ hsubVal
    change bil (jLp (hatU N - barU N) t) (ψ t) = bil (gap N t) (ψ₂ t)
    have htmapVal : jLp (hatU N - barU N) t = j ((hatU N - barU N) t) := htmap
    have hsubValue : (hatU N - barU N) t = hatU N t - barU N t := by
      exact hsubVal
    have hfirst : j ((hatU N - barU N) t) = gap N t := by
      rw [hsubValue, ← hgap]
    rw [htmapVal, hψ, hψ₂, hfirst]
  have hgapPair : Tendsto (fun k => pair₂ (gap (σ k)) ψ₂) atTop (𝓝 0) := by
    have hcont := (pair₂.flip ψ₂).continuous.tendsto (0 : Lp H 2 μ)
    simpa [Function.comp_def] using (hcont.comp hgap).comp hσ.tendsto_atTop
  have hweakGap : Tendsto (fun k => obs (hatU (σ k) - barU (σ k))) atTop (𝓝 0) := by
    apply hgapPair.congr'
    filter_upwards [] with k
    exact (hpaired (σ k)).symm
  have hpairzero : pairQ w ψ = 0 := tendsto_nhds_unique hweak hweakGap
  have hpairIntegral : pairQ w ψ = ∫ t, inner ℝ (w t) (test t) ∂μ := by
    change (ContinuousLinearMap.lpPairing μ p.q p.dual.q bil) w ψ = _
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [htestDual.coeFn_toLp] with t hψ
    change inner ℝ (w t) (ψ t) = inner ℝ (w t) (test t)
    exact congrArg (fun y : H => inner ℝ (w t) y) hψ
  have hnonneg : ∀ᵐ t ∂μ, 0 ≤ inner ℝ (w t) (test t) := Eventually.of_forall fun t => by
    change 0 ≤ inner ℝ (w t) (normalize (w t))
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
    exact mul_nonneg (inv_nonneg.mpr (le_of_lt (hdenpos (w t)))) (sq_nonneg ‖w t‖)
  have hinnerMem : MemLp (fun t => inner ℝ (w t) (test t)) 1 μ := by
    exact bil.memLp_of_bilin 1 (Lp.memLp w) htestDual
  have hint : Integrable (fun t => inner ℝ (w t) (test t)) μ :=
    memLp_one_iff_integrable.mp hinnerMem
  have hzeroAE : (fun t => inner ℝ (w t) (test t)) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnonneg hint).mp (by rw [← hpairIntegral, hpairzero])
  have hwzero : w = 0 := by
    apply Lp.ext_iff.mpr
    filter_upwards [hzeroAE, MeasureTheory.Lp.coeFn_zero H p.q μ] with t ht hzeroLp
    by_contra hne
    have hnorm0 : ‖w t‖ ≠ 0 := by
      intro hz
      apply hne
      have hwt : w t = (0 : Lp H p.q μ) t := by
        calc
          w t = (0 : H) := norm_eq_zero.mp hz
          _ = (0 : Lp H p.q μ) t := hzeroLp.symm
      exact hwt
    have hn : 0 < ‖w t‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hnorm0)
    have hc : 0 < (max (1 : ℝ) ‖w t‖)⁻¹ := inv_pos.mpr (hdenpos (w t))
    have hpos : 0 < (max (1 : ℝ) ‖w t‖)⁻¹ * ‖w t‖ ^ 2 := mul_pos hc (pow_pos hn 2)
    have hval : inner ℝ (w t) (test t) =
        (max (1 : ℝ) ‖w t‖)⁻¹ * ‖w t‖ ^ 2 := by
      simp [test, normalize, inner_smul_right]
    have ht' : inner ℝ (w t) (test t) = 0 := by simpa using ht
    rw [hval] at ht'
    linarith
  have hclass : jLp uhat - jLp u = 0 := by simpa [w] using hwzero
  have hclassAE := Lp.ext_iff.mp hclass
  have hsubAE := Lp.coeFn_sub (jLp uhat) (jLp u)
  have hhatAE := ContinuousLinearMap.coeFn_compLpL j uhat
  have huAE := ContinuousLinearMap.coeFn_compLpL j u
  have hzeroLp := MeasureTheory.Lp.coeFn_zero H p.q μ
  apply Lp.ext_iff.mpr
  filter_upwards [hclassAE, hsubAE, hhatAE, huAE, hzeroLp] with t hz hsub hhatVal huVal hzLp
  have hsubt : (jLp uhat - jLp u) t = (jLp uhat) t - (jLp u) t := by
    exact hsub
  have hz0 : (jLp uhat - jLp u) t = 0 := by
    calc
      (jLp uhat - jLp u) t = (0 : Lp H p.q μ) t := hz
      _ = 0 := hzLp
  have hdiff : (jLp uhat) t - (jLp u) t = 0 := by
    rw [← hsubt]
    exact hz0
  have hdiff' : j (uhat t) - j (u t) = 0 := by
    rw [hhatVal, huVal] at hdiff
    exact hdiff
  exact hj (sub_eq_zero.mp hdiff')



private theorem dd12_sum_limit
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {a b : ℝ} (p : PParabolic.Exponent)
    (dN bN qN : ℕ → Lp X p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (d bLim q : Lp X p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) (σ : ℕ → ℕ)
    (hσ : StrictMono σ)
    (hd : ∀ L : StrongDual ℝ (Lp X p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
      Tendsto (fun k => L (dN (σ k))) atTop (𝓝 (L d)))
    (hb : ∀ L : StrongDual ℝ (Lp X p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
      Tendsto (fun k => L (bN (σ k))) atTop (𝓝 (L bLim)))
    (hq : Tendsto qN atTop (𝓝 q))
    (hstep : ∀ N, dN N + bN N = qN N) :
    d + bLim = q := by
  apply (NormedSpace.inclusionInDoubleDualLi ℝ
    (E := Lp X p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))).injective
  ext L
  have hsum := (hd L).add (hb L)
  have hsum' : Tendsto (fun k => L (dN (σ k) + bN (σ k))) atTop
      (𝓝 (L (d + bLim))) := by
    simpa only [map_add] using hsum
  have hqL : Tendsto (fun k => L (qN (σ k))) atTop (𝓝 (L q)) :=
    (L.continuous.tendsto q).comp (hq.comp hσ.tendsto_atTop)
  have hsum'' : Tendsto (fun k => L (qN (σ k))) atTop (𝓝 (L (d + bLim))) := by
    apply hsum'.congr'
    filter_upwards [] with k
    rw [← hstep (σ k)]
  exact tendsto_nhds_unique hsum'' hqL

private theorem dd12_distributional_limit
    {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a b : ℝ} {p : PParabolic.Exponent}
    (j : X →L[ℝ] H)
    (hatU : ℕ → Lp X p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (dN : ℕ → Lp (StrongDual ℝ X) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (uhat : Lp X p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (d : Lp (StrongDual ℝ X) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (σ : ℕ → ℕ)
    (hhat : ∀ L : StrongDual ℝ (Lp X p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
      Tendsto (fun k => L (hatU (σ k))) atTop (𝓝 (L uhat)))
    (hd : ∀ L : StrongDual ℝ (Lp (StrongDual ℝ X) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
      Tendsto (fun k => L (dN (σ k))) atTop (𝓝 (L d)))
    (hAffine : ∀ N (v : X) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo a b →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ (j (hatU N t)) (j v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, dN N t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (v : X) (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hcφ : HasCompactSupport φ) (hts : tsupport φ ⊆ Set.Ioo a b) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ (j (uhat t)) (j v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
  let Lx : X →L[ℝ] ℝ := ((innerSL ℝ).flip (j v)).comp j
  let Ld : StrongDual ℝ X →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  let A := PParabolic.FunctionSpaces.Internal.Evolution.compactTimeObservation (b := a) (T := b) p Lx (deriv φ)
    (hφ.continuous_deriv (by simp))
  let B := PParabolic.FunctionSpaces.Internal.Evolution.compactTimeObservation (b := a) (T := b) p.dual Ld φ hφ.continuous
  have hLx (x : X) : Lx x = inner ℝ (j x) (j v) := by
    change ((innerSL ℝ).flip (j v)) (j x) = _
    rw [ContinuousLinearMap.flip_apply, innerSL_apply_apply]
  have hA : Tendsto (fun k => A (hatU (σ k))) atTop (𝓝 (A uhat)) := hhat A
  have hB : Tendsto (fun k => B (dN (σ k))) atTop (𝓝 (B d)) := hd B
  have hpair (k : ℕ) : A (hatU (σ k)) = - B (dN (σ k)) := by
    rw [PParabolic.FunctionSpaces.Internal.Evolution.compactTimeObservation_apply, PParabolic.FunctionSpaces.Internal.Evolution.compactTimeObservation_apply]
    change (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, Lx (hatU (σ k) t) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, Ld (dN (σ k) t) * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)
    simpa only [hLx, Ld, ContinuousLinearMap.apply_apply] using
      hAffine (σ k) v φ hφ hcφ hts
  have hA' : Tendsto (fun k => A (hatU (σ k))) atTop (𝓝 (-B d)) := by
    have hn := hB.neg
    apply hn.congr'
    filter_upwards [] with k
    exact (hpair k).symm
  have hlim : A uhat = -B d := tendsto_nhds_unique hA hA'
  rw [PParabolic.FunctionSpaces.Internal.Evolution.compactTimeObservation_apply, PParabolic.FunctionSpaces.Internal.Evolution.compactTimeObservation_apply] at hlim
  change (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, Lx (uhat t) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
    -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, Ld (d t) * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) at hlim
  simpa only [hLx, Ld, ContinuousLinearMap.apply_apply] using hlim

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_weak_limits_from_sequence_facts
    {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {a b : ℝ} (hab : a < b) (p : PParabolic.Exponent)
    [hconj : ENNReal.HolderConjugate p.q p.dual.q]
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (j : X →L[ℝ] H) (hj : Function.Injective j)
    (barU hatU : ℕ → Lp X p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (dN bN : ℕ → Lp (StrongDual ℝ X) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (q : Lp (StrongDual ℝ X) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hEnergy : (∃ C : ℝ, ∀ N, ‖barU N‖ ≤ C) ∧
      (∃ C : ℝ, ∀ N, ‖hatU N‖ ≤ C) ∧
      (∃ C : ℝ, ∀ N, ‖dN N‖ ≤ C) ∧
      (∃ C : ℝ, ∀ N, ‖bN N‖ ≤ C))
    (gap : ℕ → Lp H 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hgapProfile : ∀ N, gap N =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b]
      fun t => j (hatU N t - barU N t))
    (hgap : Tendsto gap atTop (𝓝 0))
    (hAffine : ∀ N (v : X) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo a b →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ (j (hatU N t)) (j v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, dN N t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hDavg : ∀ N, dN N =
      @PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceUniformCellAverageLp a b hab (StrongDual ℝ X)
        (inferInstance : NormedAddCommGroup (StrongDual ℝ X))
        (inferInstance : NormedSpace ℝ (StrongDual ℝ X))
        (inferInstance : CompleteSpace (StrongDual ℝ X)) p.dual.q N q - bN N)
    (hq : Tendsto (fun N =>
      @PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceUniformCellAverageLp a b hab (StrongDual ℝ X)
        (inferInstance : NormedAddCommGroup (StrongDual ℝ X))
        (inferInstance : NormedSpace ℝ (StrongDual ℝ X))
        (inferInstance : CompleteSpace (StrongDual ℝ X)) p.dual.q N q)
      atTop (𝓝 q)) :
    ∃ u uhat : Lp X p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b),
      ∃ d bLim : Lp (StrongDual ℝ X) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b),
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
      (∀ L : StrongDual ℝ (Lp X p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
        Tendsto (fun k => L (barU (σ k))) atTop (𝓝 (L u))) ∧
      (∀ L : StrongDual ℝ (Lp X p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
        Tendsto (fun k => L (hatU (σ k))) atTop (𝓝 (L uhat))) ∧
      (∀ L : StrongDual ℝ (Lp (StrongDual ℝ X) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
        Tendsto (fun k => L (dN (σ k))) atTop (𝓝 (L d))) ∧
      (∀ L : StrongDual ℝ (Lp (StrongDual ℝ X) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
        Tendsto (fun k => L (bN (σ k))) atTop (𝓝 (L bLim))) ∧
      uhat = u ∧
      (∀ (v : X) (φ : ℝ → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo a b →
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ (j (u t)) (j v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
          -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) ∧
      d + bLim = q := by
  obtain ⟨u, uhat, d, bLim, σ, hσ, hbarweak, hhatweak, hdweak, hbweak⟩ :=
    Wiener.Resolutivity.Dirichlet.dd12_four_weak_limits hab p hX barU hatU dN bN hEnergy.1 hEnergy.2.1
      hEnergy.2.2.1 hEnergy.2.2.2
  have huEq := Wiener.Resolutivity.Dirichlet.dd12_identify_limits_of_l2_gap p (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) j hj
    barU hatU u uhat σ hσ hbarweak hhatweak gap hgapProfile hgap
  have hdist := Wiener.Resolutivity.Dirichlet.dd12_distributional_limit j hatU dN uhat d σ hhatweak hdweak hAffine
  let qN : ℕ → Lp (StrongDual ℝ X) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := fun N =>
    @PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceUniformCellAverageLp a b hab (StrongDual ℝ X)
      (inferInstance : NormedAddCommGroup (StrongDual ℝ X))
      (inferInstance : NormedSpace ℝ (StrongDual ℝ X))
      (inferInstance : CompleteSpace (StrongDual ℝ X)) p.dual.q N q
  let average := qN
  have hstep : ∀ N, dN N + bN N = qN N := by
    intro N
    calc
      dN N + bN N = (average N - bN N) + bN N :=
        congrArg (fun x => x + bN N) (hDavg N)
      _ = average N := sub_add_cancel _ _
      _ = qN N := rfl
  have hqN : Tendsto qN atTop (𝓝 q) := by
    simpa only [qN] using hq
  have hsum := Wiener.Resolutivity.Dirichlet.dd12_sum_limit p dN bN qN d bLim q σ hσ hdweak hbweak hqN hstep
  refine ⟨u, uhat, d, bLim, σ, hσ, hbarweak, hhatweak, hdweak, hbweak,
    huEq, ?_, hsum⟩
  intro v φ hφ hcφ hts
  simpa only [huEq] using hdist v φ hφ hcφ hts

private theorem dd12_affineProfile_linearMap {a b : ℝ} {K : ℕ}
    (hab : a < b) (hK : 0 < K) {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : E →L[ℝ] G) (u : Fin (K + 1) → E) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) :
    f (PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab hK u t) =
      PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab hK (fun k => f (u k)) t := by
  simp only [PParabolic.FunctionSpaces.Internal.Evolution.affineProfile, map_add, map_sum, map_smul, map_sub]

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_gap_profiles {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (p : PParabolic.Exponent) {a b : ℝ} (hab : a < b) (J : V →L[ℝ] H)
    (u : (m : ℕ) → Fin (m + 2) → V)
    (barU hatU : ℕ → Lp V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hbar : ∀ m, barU m =
      (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.succ_pos m) (fun k => u m k.succ) p.q).toLp
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos m) (fun k => u m k.succ)))
    (hhat : ∀ m, hatU m =
      (PParabolic.Existence.Internal.Evolution.memLp_affineProfile hab (Nat.succ_pos m) (u m) p.q).toLp
        (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (Nat.succ_pos m) (u m) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))
    (hgap : Tendsto (fun m => (eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time a b =>
      PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (Nat.succ_pos m) (fun k => J (u m k)) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) -
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos m) (fun k => J (u m k.succ)) t)
      2 (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)).toReal ^ 2) atTop (𝓝 0)) :
    ∃ gap : ℕ → Lp H 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure a b),
      (∀ m, gap m =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b] fun t => J (hatU m t - barU m t)) ∧
      Tendsto gap atTop (𝓝 0) := by
  let raw : ℕ → PParabolic.FunctionSpaces.Evolution.Time a b → H := fun m t =>
    PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (Nat.succ_pos m) (fun k => J (u m k)) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) -
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos m) (fun k => J (u m k.succ)) t
  have hmem (m : ℕ) : MemLp (raw m) 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
    exact (PParabolic.Existence.Internal.Evolution.memLp_affineProfile hab (Nat.succ_pos m) (fun k => J (u m k)) 2).sub
      (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.succ_pos m) (fun k => J (u m k.succ)) 2)
  let gap : ℕ → Lp H 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := fun m => (hmem m).toLp (raw m)
  refine ⟨gap, ?_, ?_⟩
  · intro m
    have hb : barU m =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b]
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos m) (fun k => u m k.succ) := by
      rw [hbar m]
      exact (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.succ_pos m) (fun k => u m k.succ) p.q).coeFn_toLp
    have hh : hatU m =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b]
        (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (Nat.succ_pos m) (u m) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) := by
      rw [hhat m]
      exact (PParabolic.Existence.Internal.Evolution.memLp_affineProfile hab (Nat.succ_pos m) (u m) p.q).coeFn_toLp
    filter_upwards [(hmem m).coeFn_toLp, hb, hh] with t hg hb hh
    rw [hg, hb, hh, map_sub, Wiener.Resolutivity.Dirichlet.dd12_affineProfile_linearMap]
    rfl
  · have hnormsq : Tendsto (fun m => ‖gap m‖ ^ 2) atTop (𝓝 0) := by
      simpa only [gap, Lp.norm_toLp, raw] using hgap
    have hnorm := (Real.continuous_sqrt.tendsto 0).comp hnormsq
    change Tendsto (fun m => Real.sqrt (‖gap m‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) at hnorm
    have heq : (fun m => Real.sqrt (‖gap m‖ ^ 2)) = (fun m => ‖gap m‖) := by
      funext m
      exact Real.sqrt_sq (norm_nonneg _)
    rw [heq, Real.sqrt_zero] at hnorm
    exact (tendsto_zero_iff_norm_tendsto_zero).2 hnorm

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakAffineTransfer {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (p : PParabolic.Exponent) {a b : ℝ} (hab : a < b) (J : V →L[ℝ] H)
    (u : (m : ℕ) → Fin (m + 2) → V)
    (hatU : ℕ → Lp V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (dN : ℕ → Lp (StrongDual ℝ V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (d : ℕ → PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ V)
    (hhat : ∀ m, hatU m =
      (PParabolic.Existence.Internal.Evolution.memLp_affineProfile hab (Nat.succ_pos m) (u m) p.q).toLp
        (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (Nat.succ_pos m) (u m) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))
    (hd : ∀ m, dN m =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b] d m)
    (hraw : ∀ (m : ℕ) (v : V) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → tsupport φ ⊆ Set.Ioo a b →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ
        (PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (Nat.succ_pos m) (fun k => J (u m k)) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (J v) *
        deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, d m t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :
    ∀ (m : ℕ) (v : V) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo a b →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ (J (hatU m t)) (J v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, dN m t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
  intro m v φ hφ _hc hts
  have hh : hatU m =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b]
      (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (Nat.succ_pos m) (u m) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) := by
    rw [hhat m]
    exact (PParabolic.Existence.Internal.Evolution.memLp_affineProfile hab (Nat.succ_pos m) (u m) p.q).coeFn_toLp
  calc
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ (J (hatU m t)) (J v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ
          (PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (Nat.succ_pos m) (fun k => J (u m k)) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (J v) *
          deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
      apply integral_congr_ae
      filter_upwards [hh] with t ht
      rw [ht, Wiener.Resolutivity.Dirichlet.dd12_affineProfile_linearMap]
    _ = -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, d m t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := hraw m v φ hφ hts
    _ = -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, dN m t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
      congr 1
      apply integral_congr_ae
      filter_upwards [hd m] with t ht
      rw [ht]

end Wiener.Resolutivity.Dirichlet

end
