/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Elliptic.ContinuousDirichlet.PoissonBase
public import PParabolic.Elliptic.EllipticBoundaryCaps
public import PParabolic.Equation.Weak.ContinuousSubsolutionMaximum
public import PParabolic.Elliptic.PoissonTimeData
public import PParabolic.Elliptic.EllipticBoundaryDecay.Assembly
public import PParabolic.Dirichlet.LipschitzCylinder.DirichletBarriers.ExteriorDensity
public import PParabolic.Equation.Analysis.SmoothApproximation.TracePositivePart
public import PParabolic.Equation.Replacement.Order.BoundaryNorm
public import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.MeasureAndDensity
public import PParabolic.FunctionSpaces.TimeDependent.ProductLpFubini
public import PParabolic.Equation.Weak.Continuous.SliceTransfer
public import PParabolic.Regularity.LocalEnergy.Weak.Continuous.CompactCylinder
public import PParabolic.Regularity.Singular.Mass.Consumer
public import PParabolic.Regularity.Continuity.HomogeneousRegularity.LocallyUniformLimit
public import PParabolic.Regularity.Singular.Lower.FinalConsumer
public import PParabolic.Supersolutions.Majorants
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ContDiff ENNReal
namespace Wiener.Comparison

/-- Assuming `htrace` and `heq`, the weak Poisson solution `b` is essentially
bounded. -/
private theorem poisson_solution_ae_bounded {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hDl : PParabolic.Analysis.HasLipschitzBoundary D) (g : PParabolic.Space n → ℝ)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (b : PParabolic.FunctionSpaces.W1pFunction D p.q)
    (htrace : PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D g b) (heq : PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D hD hDb hDl b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂volume.restrict D, |b.toFun x| ≤ C := by
  obtain ⟨b₀, _htrace₀, _heq₀, huniq,
      ⟨m, M, R, hR, hball, _hgBounds, hbBounds, _hmemLp⟩⟩ :=
    PParabolic.Elliptic.Internal.Comparison.poisson_minimizer_prelim hn p D hD hDb hDl g hg
  let q : ℝ := p.val / (p.val - 1)
  let K : ℝ := (1 / (n : ℝ)) ^ (1 / (p.val - 1)) / q
  let C : ℝ := |m| + |M| + K * R ^ q
  have hden : 0 < p.val - 1 := sub_pos.mpr p.one_lt
  have hq : 0 < q := by dsimp [q]; exact div_pos p.pos hden
  have hn0 : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le (by decide : 0 < 2) hn)
  have hK : 0 ≤ K := by
    dsimp [K]
    apply div_nonneg
    · exact Real.rpow_nonneg (div_nonneg (by norm_num) hn0.le) _
    · exact hq.le
  have hRpow : 0 ≤ R ^ q := Real.rpow_nonneg (le_of_lt hR) q
  have hKR : 0 ≤ K * R ^ q := mul_nonneg hK hRpow
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hminusC : -C ≤ m := by
    dsimp [C]
    nlinarith [neg_abs_le m, abs_nonneg M, hKR]
  have hplusC : M + K * R ^ q ≤ C := by
    dsimp [C]
    nlinarith [le_abs_self M, abs_nonneg m]
  have hlen (x : PParabolic.Space n) (hx : x ∈ D) : 0 ≤ PParabolic.spatialLength x ∧ PParabolic.spatialLength x < R := by
    have hxcl : x ∈ closure D := subset_closure hx
    have hballx := hball hxcl
    have hlt : PParabolic.spatialLength x < R := by
      change PParabolic.spatialLength (x - (0 : PParabolic.Space n)) < R at hballx
      simpa only [sub_zero] using hballx
    have hnonneg : 0 ≤ PParabolic.spatialLength x := by
      rw [PParabolic.Analysis.spatialLength_eq_norm]
      exact norm_nonneg _
    exact ⟨hnonneg, hlt⟩
  have hb₀Bound : ∀ᵐ x ∂volume.restrict D, |b₀.toFun x| ≤ C := by
    filter_upwards [hbBounds, ae_restrict_mem hD.measurableSet] with x hbx hx
    have hlenx := hlen x hx
    have hpow : PParabolic.spatialLength x ^ q ≤ R ^ q :=
      Real.rpow_le_rpow hlenx.1 hlenx.2.le hq.le
    have hpowNonneg : 0 ≤ PParabolic.spatialLength x ^ q := Real.rpow_nonneg hlenx.1 q
    have hrad : K * (R ^ q - PParabolic.spatialLength x ^ q) ≤ K * R ^ q := by
      exact mul_le_mul_of_nonneg_left (sub_le_self _ hpowNonneg) hK
    have hupper : b₀.toFun x ≤ M + K * R ^ q := by
      have hraw : b₀.toFun x ≤ M + K * (R ^ q - PParabolic.spatialLength x ^ q) := by
        simpa [K, q] using hbx.2
      exact hraw.trans (add_le_add_right hrad M)
    apply abs_le.mpr
    exact ⟨hminusC.trans hbx.1, hupper.trans hplusC⟩
  have huniqB : b.toFun =ᵐ[volume.restrict D] b₀.toFun := huniq b htrace heq
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb₀Bound, huniqB] with x hbx heqx
  rw [heqx]
  exact hbx

/-- Bounded spatial data give local essential bounds for the time translate. -/
theorem _root_.PParabolic.Dirichlet.Internal.Comparison.poisson_time_translate_local_bounds {n : ℕ} (D : Set (PParabolic.Space n))
    (b : PParabolic.Space n → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ᵐ x ∂volume.restrict D, |b x| ≤ C)
    (E : Set (PParabolic.Space n × ℝ)) (hE : IsCompact E)
    (hEU : E ⊆ D ×ˢ (univ : Set ℝ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ z ∂volume.restrict E, |b z.1 - z.2| ≤ M := by
  let bad : Set (PParabolic.Space n) := {x | ¬ |b x| ≤ C}
  have hbadNull : (volume.restrict D) bad = 0 := by
    exact (ae_iff.mp hb)
  obtain ⟨N, hbadN, hNmeas, hNzero⟩ :=
    PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_measurable_null_cover
      (volume.restrict D) bad hbadNull
  have hgoodX : ∀ᵐ x ∂volume.restrict D, x ∉ N := by
    apply ae_iff.mpr
    simpa using hNzero
  have hgoodProd : ∀ᵐ z : PParabolic.Space n × ℝ ∂((volume.restrict D).prod (volume : Measure ℝ)), z.1 ∉ N := by
    apply (Measure.ae_prod_iff_ae_ae (hNmeas.compl.preimage measurable_fst)).mpr
    filter_upwards [hgoodX] with x hx
    exact Eventually.of_forall (fun _ => hx)
  let U : Set (PParabolic.Space n × ℝ) := D ×ˢ (univ : Set ℝ)
  have hUmeasure : volume.restrict U = (volume.restrict D).prod (volume : Measure ℝ) := by
    dsimp [U]
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hgoodU : ∀ᵐ z ∂volume.restrict U, z.1 ∉ N := by
    rw [hUmeasure]
    exact hgoodProd
  have hgoodE : ∀ᵐ z ∂volume.restrict E, z.1 ∉ N :=
    ae_mono (Measure.restrict_mono_set volume hEU) hgoodU
  obtain ⟨B, hB⟩ := (hE.image continuous_snd).bddAbove
  obtain ⟨A, hA⟩ := (hE.image continuous_snd).bddBelow
  let T : ℝ := max |A| |B|
  have hT : 0 ≤ T := le_trans (abs_nonneg A) (le_max_left _ _)
  have htime (z : PParabolic.Space n × ℝ) (hz : z ∈ E) : |z.2| ≤ T := by
    have hzImage : z.2 ∈ Prod.snd '' E := ⟨z, hz, rfl⟩
    have hlow := hA hzImage
    have hupp := hB hzImage
    apply abs_le.mpr
    constructor
    · have hA' : -T ≤ A := by
        dsimp [T]
        exact (neg_le_neg (le_max_left |A| |B|)).trans (neg_abs_le A)
      linarith
    · have hB' : B ≤ T := by
        dsimp [T]
        exact (le_abs_self B).trans (le_max_right |A| |B|)
      linarith
  refine ⟨C + T, add_nonneg hC hT, ?_⟩
  filter_upwards [hgoodE, ae_restrict_mem hE.isClosed.measurableSet] with z hzN hzE
  have hbx : |b z.1| ≤ C := by
    by_contra hnot
    have hbad : z.1 ∈ bad := hnot
    exact hzN (hbadN hbad)
  have ht := htime z hzE
  apply abs_le.mpr
  rcases abs_le.mp hbx with ⟨hbl, hbu⟩
  rcases abs_le.mp ht with ⟨htl, htu⟩
  constructor <;> linarith

/-- Continuous functions ordered almost everywhere are ordered at every interior point. -/
theorem _root_.PParabolic.Dirichlet.Internal.Comparison.continuous_ae_order_on_open_spacetime {n : ℕ}
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (f g : PParabolic.Space n × ℝ → ℝ) (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (hfg : f ≤ᵐ[volume.restrict U] g) :
    ∀ z ∈ U, f z ≤ g z := by
  intro z hz
  by_contra hnot
  have hstrict : g z < f z := lt_of_not_ge hnot
  have hfAt : ContinuousAt f z := (hf z hz).continuousAt (hU.mem_nhds hz)
  have hgAt : ContinuousAt g z := (hg z hz).continuousAt (hU.mem_nhds hz)
  have hdiff : ContinuousAt (fun y => f y - g y) z := hfAt.sub hgAt
  have hpos : {y | 0 < f y - g y} ∈ 𝓝 z :=
    hdiff.eventually (Ioi_mem_nhds (sub_pos.mpr hstrict))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hU.mem_nhds hz) hpos)
  have hballU : Metric.ball z r ⊆ U := by
    intro y hy
    exact (hball hy).1
  have hballPos : ∀ y ∈ Metric.ball z r, g y < f y := by
    intro y hy
    exact sub_pos.mp (hball hy).2
  have hfalse : ∀ᵐ y ∂volume.restrict (Metric.ball z r), False := by
    filter_upwards [ae_mono (Measure.restrict_mono_set volume hballU) hfg,
      ae_restrict_mem Metric.isOpen_ball.measurableSet] with y hle hy
    exact (not_le_of_gt (hballPos y hy)) hle
  have hzero : volume (Metric.ball z r) = 0 := by
    have hzeroUniv : (volume.restrict (Metric.ball z r)) Set.univ = 0 := by
      simpa using (ae_iff.mp hfalse)
    simpa using hzeroUniv
  exact ((Metric.isOpen_ball.measure_pos volume ⟨z, Metric.mem_ball_self hr⟩).ne' hzero)

/-- The local-compactness clause of Regularity selects a continuous representative. -/
private theorem exists_continuous_representative_from_regularity
    {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSolution p U u)
    (hlocal : ∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ j : ℕ, ∀ᵐ z ∂volume.restrict E,
        |(fun _ : ℕ => u) j z| ≤ M)
    (hreg :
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
            ∀ x ∈ E, ∀ y ∈ E, dist x y < δ → |v x - v y| < ε) ∧
      (∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
        ∀ u : ℕ → PParabolic.Space n × ℝ → ℝ,
        (∀ j, PParabolic.IsWeakSolution p U (u j)) →
        (∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
          ∃ M : ℝ, 0 ≤ M ∧ ∀ j, ∀ᵐ z ∂volume.restrict E, |u j z| ≤ M) →
        ∃ (v : ℕ → PParabolic.Space n × ℝ → ℝ) (f : PParabolic.Space n × ℝ → ℝ) (φ : ℕ → ℕ),
          (∀ j, v j =ᵐ[volume.restrict U] u j ∧
            PParabolic.IsPParabolic p U (v j)) ∧
          StrictMono φ ∧ PParabolic.IsPParabolic p U f ∧
          ∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
            TendstoUniformlyOn (fun j => v (φ j)) f atTop E) ∧
      (∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
        ∀ (v : ℕ → PParabolic.Space n × ℝ → ℝ) (f : PParabolic.Space n × ℝ → ℝ),
        (∀ j, PParabolic.IsPParabolic p U (v j)) →
        (∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
          ∃ M : ℝ, ∀ j, ∀ z ∈ E, |v j z| ≤ M) →
        (∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
          TendstoUniformlyOn v f atTop E) → PParabolic.IsPParabolic p U f)) :
    ∃ f : PParabolic.Space n × ℝ → ℝ,
      f =ᵐ[volume.restrict U] u ∧ ContinuousOn f U := by
  have hseq : ∀ j : ℕ, PParabolic.IsWeakSolution p U ((fun _ : ℕ => u) j) :=
    fun _ => hu
  obtain ⟨v, f, φ, hv, _hφ, hf, hlim⟩ := hreg.2.2.1 U hU (fun _ : ℕ => u) hseq hlocal
  have hvEq (j : ℕ) : v j =ᵐ[volume.restrict U] u := by
    simpa using (hv j).1
  have hvContinuous (j : ℕ) : ContinuousOn (v j) U := (hv j).2.1
  have hpointEq (j k : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ U) : v j z = v k z := by
    have hle : v j ≤ᵐ[volume.restrict U] v k := by
      filter_upwards [hvEq j, hvEq k] with y hyj hyk
      rw [hyj, hyk]
    have hge : v k ≤ᵐ[volume.restrict U] v j := by
      filter_upwards [hvEq k, hvEq j] with y hyk hyj
      rw [hyk, hyj]
    exact le_antisymm
      (PParabolic.Dirichlet.Internal.Comparison.continuous_ae_order_on_open_spacetime
        U hU (v j) (v k) (hvContinuous j) (hvContinuous k) hle z hz)
      (PParabolic.Dirichlet.Internal.Comparison.continuous_ae_order_on_open_spacetime
        U hU (v k) (v j) (hvContinuous k) (hvContinuous j) hge z hz)
  have hpointLimit (z : PParabolic.Space n × ℝ) (hz : z ∈ U) : f z = v 0 z := by
    have hsingleton : TendstoUniformlyOn (fun j => v (φ j)) f atTop ({z} : Set (PParabolic.Space n × ℝ)) :=
      hlim {z} isCompact_singleton (by
        intro y hy
        simpa only [Set.mem_singleton_iff] using hy.symm ▸ hz)
    have hconv : Tendsto (fun j : ℕ => v (φ j) z) atTop (𝓝 (f z)) := by
      apply Metric.tendsto_atTop.mpr
      intro ε hε
      have hev := (Metric.tendstoUniformlyOn_iff.mp hsingleton) ε hε
      have hevx : ∀ᶠ j : ℕ in atTop, dist (v (φ j) z) (f z) < ε := by
        filter_upwards [hev] with j hj
        simpa [dist_comm] using hj z (by simp)
      exact Filter.eventually_atTop.mp hevx
    have hconstant : (fun j : ℕ => v (φ j) z) = fun _ => v 0 z := by
      funext j
      exact hpointEq (φ j) 0 z hz
    have hconv' : Tendsto (fun j : ℕ => v (φ j) z) atTop (𝓝 (v 0 z)) := by
      rw [hconstant]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hconv hconv'
  refine ⟨f, ?_, hf.1⟩
  filter_upwards [hvEq 0, ae_restrict_mem hU.measurableSet] with z hzEq hzU
  rw [hpointLimit z hzU, hzEq]


/-- The Poisson time translate has a continuous representative on the open cylinder. -/
theorem _root_.PParabolic.Dirichlet.Internal.Comparison.exists_poisson_time_translate_continuous_representative
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val) (hp2 : p.val ≠ 2)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hDl : PParabolic.Analysis.HasLipschitzBoundary D) (g : PParabolic.Space n → ℝ)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (b : PParabolic.FunctionSpaces.W1pFunction D p.q)
    (htrace : PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D g b) (heq : PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D hD hDb hDl b)
    (hreg :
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
            ∀ x ∈ E, ∀ y ∈ E, dist x y < δ → |v x - v y| < ε) ∧
      (∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
        ∀ u : ℕ → PParabolic.Space n × ℝ → ℝ,
        (∀ j, PParabolic.IsWeakSolution p U (u j)) →
        (∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
          ∃ M : ℝ, 0 ≤ M ∧ ∀ j, ∀ᵐ z ∂volume.restrict E, |u j z| ≤ M) →
        ∃ (v : ℕ → PParabolic.Space n × ℝ → ℝ) (f : PParabolic.Space n × ℝ → ℝ) (φ : ℕ → ℕ),
          (∀ j, v j =ᵐ[volume.restrict U] u j ∧
            PParabolic.IsPParabolic p U (v j)) ∧
          StrictMono φ ∧ PParabolic.IsPParabolic p U f ∧
          ∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
            TendstoUniformlyOn (fun j => v (φ j)) f atTop E) ∧
      (∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
        ∀ (v : ℕ → PParabolic.Space n × ℝ → ℝ) (f : PParabolic.Space n × ℝ → ℝ),
        (∀ j, PParabolic.IsPParabolic p U (v j)) →
        (∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
          ∃ M : ℝ, ∀ j, ∀ z ∈ E, |v j z| ≤ M) →
        (∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
          TendstoUniformlyOn v f atTop E) → PParabolic.IsPParabolic p U f)) :
    ∃ f : PParabolic.Space n × ℝ → ℝ,
      f =ᵐ[volume.restrict (D ×ˢ (univ : Set ℝ))]
        (fun z => b.toFun z.1 - z.2) ∧
      ContinuousOn f (D ×ˢ (univ : Set ℝ)) := by
  let U : Set (PParabolic.Space n × ℝ) := D ×ˢ (univ : Set ℝ)
  let u : PParabolic.Space n × ℝ → ℝ := fun z => b.toFun z.1 - z.2
  have hU : IsOpen U := hD.prod isOpen_univ
  have hu : PParabolic.IsWeakSolution p U u := by
    simpa [U, u] using
      (PParabolic.Elliptic.Internal.Comparison.poisson_subtract_time_is_weak_solution p D hD hDb hDl b heq).1
  obtain ⟨C, hC, hbBound⟩ :=
    Wiener.Comparison.poisson_solution_ae_bounded hn p D hD hDb hDl g hg b htrace heq
  have hlocal : ∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ j : ℕ, ∀ᵐ z ∂volume.restrict E,
        |(fun _ : ℕ => u) j z| ≤ M := by
    intro E hE hEU
    obtain ⟨M, hM, hMbound⟩ :=
      PParabolic.Dirichlet.Internal.Comparison.poisson_time_translate_local_bounds D b.toFun C hC hbBound E hE hEU
    refine ⟨M, hM, fun j => ?_⟩
    simpa [u] using hMbound
  have hpReg :
      (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val := by
    rcases lt_or_gt_of_ne hp2 with hpLt | hpGt
    · exact Or.inl ⟨hp, hpLt⟩
    · exact Or.inr hpGt
  exact Wiener.Comparison.exists_continuous_representative_from_regularity p U hU u hu hlocal hreg


/-- A good time slice of the continuous translate is a continuous spatial representative. -/
theorem _root_.PParabolic.Dirichlet.Internal.Comparison.exists_spatial_continuous_representative_of_time_translate
    {n : ℕ} (D : Set (PParabolic.Space n)) (hD : IsOpen D) (b : PParabolic.Space n → ℝ)
    (f : PParabolic.Space n × ℝ → ℝ)
    (hf : f =ᵐ[volume.restrict (D ×ˢ (univ : Set ℝ))]
      (fun z => b z.1 - z.2))
    (hcont : ContinuousOn f (D ×ˢ (univ : Set ℝ))) :
    ∃ v : PParabolic.Space n → ℝ,
      v =ᵐ[volume.restrict D] b ∧ ContinuousOn v D := by
  have hUmeasure : volume.restrict (D ×ˢ (univ : Set ℝ)) =
      (volume.restrict D).prod (volume : Measure ℝ) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hfprod : f =ᵐ[(volume.restrict D).prod (volume : Measure ℝ)]
      (fun z => b z.1 - z.2) := by
    rw [← hUmeasure]
    exact hf
  have hswap : ∀ᵐ z : ℝ × PParabolic.Space n ∂(volume.prod (volume.restrict D)),
      f (z.2, z.1) = b z.2 - z.1 := by
    exact (Measure.measurePreserving_swap (μ := volume)
      (ν := volume.restrict D)).quasiMeasurePreserving.ae hfprod
  have hsections := Measure.ae_ae_of_ae_prod hswap
  obtain ⟨t0, ht0⟩ := hsections.exists
  let v : PParabolic.Space n → ℝ := fun x => f (x, t0) + t0
  have hslice : ContinuousOn (fun x => f (x, t0)) D := by
    apply hcont.comp (continuousOn_id.prodMk continuousOn_const)
    intro x hx
    exact ⟨hx, mem_univ _⟩
  have hvae : v =ᵐ[volume.restrict D] b := by
    filter_upwards [ht0, ae_restrict_mem hD.measurableSet] with x hxEq hxD
    dsimp [v]
    rw [hxEq]
    ring
  exact ⟨v, hvae, hslice.add continuousOn_const⟩


/-- The Poisson solution has a continuous representative in the open domain. -/
theorem _root_.PParabolic.Dirichlet.Internal.Comparison.exists_continuous_poisson_representative_interior
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val) (hp2 : p.val ≠ 2)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hDl : PParabolic.Analysis.HasLipschitzBoundary D) (g : PParabolic.Space n → ℝ)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (b : PParabolic.FunctionSpaces.W1pFunction D p.q)
    (htrace : PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D g b) (heq : PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D hD hDb hDl b)
    (hreg :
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
            ∀ x ∈ E, ∀ y ∈ E, dist x y < δ → |v x - v y| < ε) ∧
      (∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
        ∀ u : ℕ → PParabolic.Space n × ℝ → ℝ,
        (∀ j, PParabolic.IsWeakSolution p U (u j)) →
        (∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
          ∃ M : ℝ, 0 ≤ M ∧ ∀ j, ∀ᵐ z ∂volume.restrict E, |u j z| ≤ M) →
        ∃ (v : ℕ → PParabolic.Space n × ℝ → ℝ) (f : PParabolic.Space n × ℝ → ℝ) (φ : ℕ → ℕ),
          (∀ j, v j =ᵐ[volume.restrict U] u j ∧
            PParabolic.IsPParabolic p U (v j)) ∧
          StrictMono φ ∧ PParabolic.IsPParabolic p U f ∧
          ∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
            TendstoUniformlyOn (fun j => v (φ j)) f atTop E) ∧
      (∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
        ∀ (v : ℕ → PParabolic.Space n × ℝ → ℝ) (f : PParabolic.Space n × ℝ → ℝ),
        (∀ j, PParabolic.IsPParabolic p U (v j)) →
        (∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
          ∃ M : ℝ, ∀ j, ∀ z ∈ E, |v j z| ≤ M) →
        (∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
          TendstoUniformlyOn v f atTop E) → PParabolic.IsPParabolic p U f)) :
    ∃ v : PParabolic.Space n → ℝ,
      v =ᵐ[volume.restrict D] b.toFun ∧ ContinuousOn v D := by
  obtain ⟨f, hf, hcont⟩ := PParabolic.Dirichlet.Internal.Comparison.exists_poisson_time_translate_continuous_representative
    hn p hp hp2 D hD hDb hDl g hg b htrace heq hreg
  exact PParabolic.Dirichlet.Internal.Comparison.exists_spatial_continuous_representative_of_time_translate D hD b.toFun f hf hcont


/-- Assuming `htrace` and `heq`, both boundary positive parts of the weak
Poisson solution satisfy the exterior-density decay estimate. -/
theorem _root_.PParabolic.Dirichlet.Internal.Comparison.poisson_boundary_parts_decay_data {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val) (hp2 : p.val ≠ 2)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hDl : PParabolic.Analysis.HasLipschitzBoundary D) (g : PParabolic.Space n → ℝ)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (b : PParabolic.FunctionSpaces.W1pFunction D p.q)
    (htrace : PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D g b) (heq : PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D hD hDb hDl b)
    (x0 : PParabolic.Space n) (hx0 : x0 ∈ frontier D) (ε : ℝ) (hε : 0 < ε) :
    ∃ ν r0, 0 < ν ∧ 0 < r0 ∧
      PParabolic.Elliptic.Internal.Comparison.BoundaryDecayData p ν D x0 r0 1
        (fun x => max (b.toFun x - g x0 - ε) 0)
        (fun x => if g x0 + ε < b.toFun x then PParabolic.HilbertVec.ofVec (b.grad x) else 0) ∧
      PParabolic.Elliptic.Internal.Comparison.BoundaryDecayData p ν D x0 r0 1
        (fun x => max (g x0 - ε - b.toFun x) 0)
        (fun x => if b.toFun x < g x0 - ε then -PParabolic.HilbertVec.ofVec (b.grad x) else 0) ∧
      Tendsto (PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 (fun x => max (b.toFun x - g x0 - ε) 0))
        (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 (fun x => max (g x0 - ε - b.toFun x) 0))
        (𝓝[>] 0) (𝓝 0) := by
  let wp : PParabolic.Space n → ℝ := fun x => max (b.toFun x - g x0 - ε) 0
  let wm : PParabolic.Space n → ℝ := fun x => max (g x0 - ε - b.toFun x) 0
  let Gp : PParabolic.Space n → PParabolic.HilbertVec n := fun x =>
    if g x0 + ε < b.toFun x then PParabolic.HilbertVec.ofVec (b.grad x) else 0
  let Gm : PParabolic.Space n → PParabolic.HilbertVec n := fun x =>
    if b.toFun x < g x0 - ε then -PParabolic.HilbertVec.ofVec (b.grad x) else 0
  obtain ⟨rCap, hrCap, _hosc, hparts⟩ :=
    PParabolic.Elliptic.Internal.Comparison.poisson_boundary_positive_parts hn p D hD hDb hDl g hg b htrace heq x0 hx0 ε hε
  dsimp only [wp, wm, Gp, Gm] at hparts
  rcases hparts with ⟨htraceP, htraceM, hsubP, _hsubM0, hsubM⟩
  obtain ⟨ν, rExt, hν, hrExt, hdens⟩ :=
    PParabolic.Dirichlet.Internal.Comparison.lipschitz_boundary_exterior_density hn D hD hDl x0 hx0
  let r0 : ℝ := min rCap rExt
  have hr0 : 0 < r0 := by dsimp [r0]; exact lt_min hrCap hrExt
  have hballCap : PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0 ⊆ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 rCap := by
    intro x hx
    change PParabolic.spatialLength (x - x0) < rCap
    change PParabolic.spatialLength (x - x0) < r0 at hx
    exact hx.trans_le (min_le_left _ _)
  have hballExt : PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0 ⊆ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 rExt := by
    intro x hx
    change PParabolic.spatialLength (x - x0) < rExt
    change PParabolic.spatialLength (x - x0) < r0 at hx
    exact hx.trans_le (min_le_right _ _)
  have hdensSmall : ∀ s : ℝ, 0 < s → s ≤ r0 →
      ENNReal.ofReal ν * volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 s) ≤
        volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 s \ D) := by
    intro s hs hsr
    have hvol : volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 s) = volume (PParabolic.Elliptic.Internal.Comparison.centeredBall (0 : PParabolic.Space n) s) := by
      have hmap : Measure.map (fun x : PParabolic.Space n => x-x0) volume = volume := by
        simpa only [sub_eq_add_neg] using (map_add_right_eq_self volume (-x0))
      have hpre : (id - fun _ : PParabolic.Space n => x0) ⁻¹' PParabolic.Elliptic.Internal.Comparison.centeredBall (0 : PParabolic.Space n) s =
          PParabolic.Elliptic.Internal.Comparison.centeredBall x0 s := by
        ext x
        simp [PParabolic.Elliptic.Internal.Comparison.centeredBall]
      have h := congrArg (fun μ : Measure (PParabolic.Space n) => μ (PParabolic.Elliptic.Internal.Comparison.centeredBall (0 : PParabolic.Space n) s)) hmap
      change (Measure.map (id - fun _ : PParabolic.Space n => x0) volume)
        (PParabolic.Elliptic.Internal.Comparison.centeredBall (0 : PParabolic.Space n) s) = _ at h
      rw [Measure.map_apply (measurable_id.sub
        (measurable_const : Measurable fun _ : PParabolic.Space n => x0))
        (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen (0 : PParabolic.Space n) s).measurableSet] at h
      rw [hpre] at h
      exact h
    rw [hvol]
    exact hdens s hs (hsr.trans (min_le_right rCap rExt))
  have htracePSmall : PParabolic.Elliptic.Internal.Comparison.HasLocalZeroTrace p D x0 r0 wp := by
    intro χ hχ hcχ hsχ
    exact htraceP χ hχ hcχ (hsχ.trans hballCap)
  have htraceMSmall : PParabolic.Elliptic.Internal.Comparison.HasLocalZeroTrace p D x0 r0 wm := by
    intro χ hχ hcχ hsχ
    exact htraceM χ hχ hcχ (hsχ.trans hballCap)
  have hsubPSmall : PParabolic.Elliptic.Internal.Comparison.LocalEllipticSubsolution p D x0 r0 wp Gp 1 := by
    rcases hsubP with ⟨hBS, hineq⟩
    refine ⟨?_, ?_⟩
    · intro r hr hrr
      exact hBS r hr (lt_of_lt_of_le hrr (min_le_left rCap rExt))
    · intro φ hφ hcφ hsφ
      exact hineq φ hφ hcφ (hsφ.trans hballCap)
  have hsubMSmall : PParabolic.Elliptic.Internal.Comparison.LocalEllipticSubsolution p D x0 r0 wm Gm 1 := by
    rcases hsubM with ⟨hBS, hineq⟩
    refine ⟨?_, ?_⟩
    · intro r hr hrr
      exact hBS r hr (lt_of_lt_of_le hrr (min_le_left rCap rExt))
    · intro φ hφ hcφ hsφ
      exact hineq φ hφ hcφ (hsφ.trans hballCap)
  have hposP : ∀ᵐ x ∂volume.restrict (D ∩ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0), 0 ≤ wp x :=
    Eventually.of_forall fun x => le_max_right _ _
  have hposM : ∀ᵐ x ∂volume.restrict (D ∩ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0), 0 ≤ wm x :=
    Eventually.of_forall fun x => le_max_right _ _
  obtain ⟨C, hC, hbBound⟩ :=
    Wiener.Comparison.poisson_solution_ae_bounded hn p D hD hDb hDl g hg b htrace heq
  let BP : ℝ := C + |g x0 + ε|
  have hboundP : ∃ B : ℝ,
      ∀ᵐ x ∂volume.restrict (D ∩ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0), wp x ≤ B := by
    refine ⟨BP, ?_⟩
    have hbSmall : ∀ᵐ x ∂volume.restrict (D ∩ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0),
        |b.toFun x| ≤ C :=
      ae_mono (Measure.restrict_mono_set volume inter_subset_left) hbBound
    have hBP : 0 ≤ BP := by dsimp [BP]; positivity
    filter_upwards [hbSmall] with x hx
    have hupper : b.toFun x - g x0 - ε ≤ BP := by
      have hbx := (abs_le.mp hx).2
      have hc : -(g x0 + ε) ≤ |g x0 + ε| := by
        simpa only [abs_neg] using (le_abs_self (-(g x0 + ε)))
      dsimp [BP]
      linarith
    exact max_le hupper hBP
  let BM : ℝ := C + |g x0 - ε|
  have hboundM : ∃ B : ℝ,
      ∀ᵐ x ∂volume.restrict (D ∩ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0), wm x ≤ B := by
    refine ⟨BM, ?_⟩
    have hbSmall : ∀ᵐ x ∂volume.restrict (D ∩ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0),
        |b.toFun x| ≤ C :=
      ae_mono (Measure.restrict_mono_set volume inter_subset_left) hbBound
    have hBM : 0 ≤ BM := by dsimp [BM]; positivity
    filter_upwards [hbSmall] with x hx
    have hupper : g x0 - ε - b.toFun x ≤ BM := by
      have hbx := (abs_le.mp hx).1
      have hc := le_abs_self (g x0 - ε)
      dsimp [BM]
      linarith
    exact max_le hupper hBM
  have hdataP : PParabolic.Elliptic.Internal.Comparison.BoundaryDecayData p ν D x0 r0 1 wp Gp :=
    ⟨hD, hDl, hx0, hr0, by norm_num, hdensSmall, hsubPSmall,
      htracePSmall, hposP, hboundP⟩
  have hdataM : PParabolic.Elliptic.Internal.Comparison.BoundaryDecayData p ν D x0 r0 1 wm Gm :=
    ⟨hD, hDl, hx0, hr0, by norm_num, hdensSmall, hsubMSmall,
      htraceMSmall, hposM, hboundM⟩
  have hpReg :
      (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val := by
    rcases lt_or_gt_of_ne hp2 with hpLt | hpGt
    · exact Or.inl ⟨hp, hpLt⟩
    · exact Or.inr hpGt
  obtain ⟨γ, Cdec, hγ, hγ1, hCdec, hdecay⟩ :=
    PParabolic.Elliptic.Internal.Comparison.elliptic_zero_boundary_decay_from_original_data hn p hpReg ν hν
  have hdecayP := hdecay D x0 r0 1 wp Gp hdataP
  have hdecayM := hdecay D x0 r0 1 wm Gm hdataM
  exact ⟨ν, r0, hν, hr0, hdataP, hdataM, hdecayP.2, hdecayM.2⟩


/-- A boundary maximum tending to zero is uniformly small on all sufficiently small balls. -/
theorem _root_.PParabolic.Dirichlet.Internal.Comparison.boundaryMaximum_tendsto_small_radius {n : ℕ}
    (D : Set (PParabolic.Space n)) (x0 : PParabolic.Space n) (w : PParabolic.Space n → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hlim : Tendsto (PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w) (𝓝[>] (0 : ℝ)) (𝓝 (0 : EReal))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r < δ →
      PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w r < (ε : EReal) := by
  have hevent : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w r < (ε : EReal) :=
    hlim.eventually (Iio_mem_nhds (EReal.coe_pos.mpr hε))
  have hset : {r : ℝ | PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w r < (ε : EReal)} ∈
      𝓝[>] (0 : ℝ) := Filter.eventually_iff.mp hevent
  rcases mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hset with ⟨u, hu, hus⟩
  rcases Metric.mem_nhds_iff.mp hu with ⟨δ, hδ, hball⟩
  refine ⟨δ, hδ, ?_⟩
  intro r hr hrd
  have hrball : r ∈ Metric.ball (0 : ℝ) δ := by
    change dist r (0 : ℝ) < δ
    rw [Real.dist_eq]
    simpa only [sub_zero, abs_of_pos hr] using hrd
  exact hus ⟨hball hrball, hr⟩

/-- Continuous functions ordered almost everywhere on an open set are ordered pointwise. -/
theorem _root_.PParabolic.Dirichlet.Internal.Comparison.continuous_ae_order_on_open_spatial {n : ℕ}
    (U : Set (PParabolic.Space n)) (hU : IsOpen U) (f g : PParabolic.Space n → ℝ)
    (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (hfg : f ≤ᵐ[volume.restrict U] g) :
    ∀ x ∈ U, f x ≤ g x := by
  intro x hx
  by_contra hnot
  have hstrict : g x < f x := lt_of_not_ge hnot
  have hfAt : ContinuousAt f x := (hf x hx).continuousAt (hU.mem_nhds hx)
  have hgAt : ContinuousAt g x := (hg x hx).continuousAt (hU.mem_nhds hx)
  have hdiff : ContinuousAt (fun y => f y - g y) x := hfAt.sub hgAt
  have hpos : {y | 0 < f y - g y} ∈ 𝓝 x :=
    hdiff.eventually (Ioi_mem_nhds (sub_pos.mpr hstrict))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hU.mem_nhds hx) hpos)
  have hballU : Metric.ball x r ⊆ U := by
    intro y hy
    exact (hball hy).1
  have hballPos : ∀ y ∈ Metric.ball x r, g y < f y := by
    intro y hy
    exact sub_pos.mp (hball hy).2
  have hfalse : ∀ᵐ y ∂volume.restrict (Metric.ball x r), False := by
    filter_upwards [ae_mono (Measure.restrict_mono_set volume hballU) hfg,
      ae_restrict_mem Metric.isOpen_ball.measurableSet] with y hle hy
    exact (not_le_of_gt (hballPos y hy)) hle
  have hzero : volume (Metric.ball x r) = 0 := by
    have hzeroUniv : (volume.restrict (Metric.ball x r)) Set.univ = 0 := by
      simpa using (ae_iff.mp hfalse)
    simpa using hzeroUniv
  exact ((Metric.isOpen_ball.measure_pos volume ⟨x, Metric.mem_ball_self hr⟩).ne' hzero)


/-- The interior representative approaches the prescribed datum at every frontier point. -/
theorem _root_.PParabolic.Dirichlet.Internal.Comparison.poisson_solution_boundary_limit {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val) (hp2 : p.val ≠ 2)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hDl : PParabolic.Analysis.HasLipschitzBoundary D) (g : PParabolic.Space n → ℝ)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (b : PParabolic.FunctionSpaces.W1pFunction D p.q)
    (htrace : PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D g b)
    (heq : PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D hD hDb hDl b)
    (v : PParabolic.Space n → ℝ) (hv : v =ᵐ[volume.restrict D] b.toFun)
    (hvcont : ContinuousOn v D) (x0 : PParabolic.Space n) (hx0 : x0 ∈ frontier D) :
    ∃ F : PParabolic.Space n → ℝ, (∀ x ∈ D, F x = v x) ∧ (∀ x ∉ D, F x = g x) ∧
      Tendsto F (𝓝 x0) (𝓝 (g x0)) := by
  classical
  let F : PParabolic.Space n → ℝ := fun x => if x ∈ D then v x else g x
  refine ⟨F, ?_, ?_, ?_⟩
  · intro x hx
    simp [F, hx]
  · intro x hx
    simp [F, hx]
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    let e : ℝ := ε / 3
    have he : 0 < e := by dsimp [e]; linarith
    obtain ⟨ν, r0, hν, hr0, hdataP, hdataM, hlimP, hlimM⟩ :=
      PParabolic.Dirichlet.Internal.Comparison.poisson_boundary_parts_decay_data hn p hp hp2 D hD hDb hDl g hg b htrace heq x0 hx0 e he
    obtain ⟨δP, hδP, hsmallP⟩ :=
      PParabolic.Dirichlet.Internal.Comparison.boundaryMaximum_tendsto_small_radius D x0
        (fun x => max (b.toFun x - g x0 - e) 0) e he hlimP
    obtain ⟨δM, hδM, hsmallM⟩ :=
      PParabolic.Dirichlet.Internal.Comparison.boundaryMaximum_tendsto_small_radius D x0
        (fun x => max (g x0 - e - b.toFun x) 0) e he hlimM
    obtain ⟨rOsc, hrOsc, hosc⟩ :=
      PParabolic.Elliptic.Internal.Comparison.exists_centeredBall_oscillation_radius g hg.continuous x0 e he
    let ρ : ℝ := min (min δP δM) rOsc / 2
    have hρ : 0 < ρ := by dsimp [ρ]; positivity
    have hminP : min (min δP δM) rOsc ≤ δP :=
      (min_le_left _ _).trans (min_le_left _ _)
    have hminM : min (min δP δM) rOsc ≤ δM :=
      (min_le_left _ _).trans (min_le_right _ _)
    have hminOsc : min (min δP δM) rOsc ≤ rOsc := min_le_right _ _
    have hρP : ρ < δP := by dsimp [ρ]; nlinarith
    have hρM : ρ < δM := by dsimp [ρ]; nlinarith
    have hρOsc : ρ < rOsc := by dsimp [ρ]; nlinarith
    have hsP := hsmallP ρ hρ hρP
    have hsM := hsmallM ρ hρ hρM
    let U : Set (PParabolic.Space n) := D ∩ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 ρ
    have hU : IsOpen U := by
      dsimp [U]
      exact hD.inter (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 ρ)
    let fP : PParabolic.Space n → EReal := fun x =>
      ((D.indicator (fun y => max (b.toFun y - g x0 - e) 0) x : ℝ) : EReal)
    let fM : PParabolic.Space n → EReal := fun x =>
      ((D.indicator (fun y => max (g x0 - e - b.toFun y) 0) x : ℝ) : EReal)
    have hessPRaw : ∀ᵐ x ∂volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 ρ),
        fP x ≤ essSup fP (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 ρ)) := ae_le_essSup
    have hessMRaw : ∀ᵐ x ∂volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 ρ),
        fM x ≤ essSup fM (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 ρ)) := ae_le_essSup
    have hessP : ∀ᵐ x ∂volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 ρ),
        ((D.indicator (fun y => max (b.toFun y - g x0 - e) 0) x : ℝ) : EReal) ≤
          PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 (fun y => max (b.toFun y - g x0 - e) 0) ρ := by
      simpa only [fP, PParabolic.Elliptic.Internal.Comparison.boundaryMaximum] using hessPRaw
    have hessM : ∀ᵐ x ∂volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 ρ),
        ((D.indicator (fun y => max (g x0 - e - b.toFun y) 0) x : ℝ) : EReal) ≤
          PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 (fun y => max (g x0 - e - b.toFun y) 0) ρ := by
      simpa only [fM, PParabolic.Elliptic.Internal.Comparison.boundaryMaximum] using hessMRaw
    have hsupPball : ∀ᵐ x ∂volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 ρ),
        ((D.indicator (fun y => max (b.toFun y - g x0 - e) 0) x : ℝ) : EReal) < (e : EReal) := by
      filter_upwards [hessP] with x hx
      exact hx.trans_lt hsP
    have hsupMball : ∀ᵐ x ∂volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 ρ),
        ((D.indicator (fun y => max (g x0 - e - b.toFun y) 0) x : ℝ) : EReal) < (e : EReal) := by
      filter_upwards [hessM] with x hx
      exact hx.trans_lt hsM
    have hsupP : ∀ᵐ x ∂volume.restrict U,
        ((D.indicator (fun y => max (b.toFun y - g x0 - e) 0) x : ℝ) : EReal) < (e : EReal) :=
      ae_mono (Measure.restrict_mono_set volume inter_subset_right) hsupPball
    have hsupM : ∀ᵐ x ∂volume.restrict U,
        ((D.indicator (fun y => max (g x0 - e - b.toFun y) 0) x : ℝ) : EReal) < (e : EReal) :=
      ae_mono (Measure.restrict_mono_set volume inter_subset_right) hsupMball
    have hvU : v =ᵐ[volume.restrict U] b.toFun :=
      ae_mono (Measure.restrict_mono_set volume inter_subset_left) hv
    have hvcontU : ContinuousOn v U := hvcont.mono inter_subset_left
    have hplusCont : ContinuousOn (fun x => max (v x - g x0 - e) 0) U := by
      fun_prop
    have hminusCont : ContinuousOn (fun x => max (g x0 - e - v x) 0) U := by
      fun_prop
    have hplusAE : ∀ᵐ x ∂volume.restrict U, max (v x - g x0 - e) 0 ≤ e := by
      filter_upwards [hsupP, hvU, ae_restrict_mem (hU.measurableSet)] with x hxP hxv hxU
      have hxP' : (max (b.toFun x - g x0 - e) 0 : ℝ) < e := by
        have hxP'' := hxP
        have hxD : x ∈ D := hxU.1
        simp only [Set.indicator_of_mem hxD] at hxP''
        exact EReal.coe_lt_coe_iff.mp hxP''
      rw [← hxv] at hxP'
      exact le_of_lt hxP'
    have hminusAE : ∀ᵐ x ∂volume.restrict U, max (g x0 - e - v x) 0 ≤ e := by
      filter_upwards [hsupM, hvU, ae_restrict_mem (hU.measurableSet)] with x hxM hxv hxU
      have hxM' : (max (g x0 - e - b.toFun x) 0 : ℝ) < e := by
        have hxM'' := hxM
        have hxD : x ∈ D := hxU.1
        simp only [Set.indicator_of_mem hxD] at hxM''
        exact EReal.coe_lt_coe_iff.mp hxM''
      rw [← hxv] at hxM'
      exact le_of_lt hxM'
    have hplusPoint := PParabolic.Dirichlet.Internal.Comparison.continuous_ae_order_on_open_spatial U hU
      (fun x => max (v x - g x0 - e) 0) (fun _ => e)
      hplusCont continuousOn_const hplusAE
    have hminusPoint := PParabolic.Dirichlet.Internal.Comparison.continuous_ae_order_on_open_spatial U hU
      (fun x => max (g x0 - e - v x) 0) (fun _ => e)
      hminusCont continuousOn_const hminusAE
    have hpoint (y : PParabolic.Space n) (hyD : y ∈ D) (hyB : y ∈ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 ρ) :
        |v y - g x0| ≤ 2*e := by
      have hplus := hplusPoint y ⟨hyD, hyB⟩
      have hminus := hminusPoint y ⟨hyD, hyB⟩
      have hu : v y - g x0 - e ≤ e := (le_max_left _ _).trans hplus
      have hl : g x0 - e - v y ≤ e := (le_max_left _ _).trans hminus
      apply abs_le.mpr
      constructor <;> linarith
    have hxBall : x0 ∈ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 ρ := by
      change PParabolic.spatialLength (x0 - x0) < ρ
      rw [sub_self, PParabolic.Analysis.spatialLength_eq_norm]
      simp [hρ]
    have hballMem : PParabolic.Elliptic.Internal.Comparison.centeredBall x0 ρ ∈ 𝓝 x0 :=
      (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 ρ).mem_nhds hxBall
    filter_upwards [hballMem] with y hy
    have hyOsc : y ∈ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 rOsc := by
      change PParabolic.spatialLength (y - x0) < rOsc
      exact (show PParabolic.spatialLength (y-x0) < ρ from hy).trans hρOsc
    by_cases hyD : y ∈ D
    · have hval := hpoint y hyD hy
      rw [Real.dist_eq]
      simp [F, hyD]
      dsimp [e] at hval ⊢
      nlinarith
    · have hosc' := hosc y hyOsc
      rw [Real.dist_eq]
      simp [F, hyD]
      dsimp [e] at hosc' ⊢
      linarith


/-- The interior representative extends continuously to the closure with the given trace. -/
theorem _root_.PParabolic.Dirichlet.Internal.Comparison.exists_continuous_poisson_extension {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val) (hp2 : p.val ≠ 2)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hDl : PParabolic.Analysis.HasLipschitzBoundary D) (g : PParabolic.Space n → ℝ)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (b : PParabolic.FunctionSpaces.W1pFunction D p.q)
    (htrace : PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D g b)
    (heq : PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D hD hDb hDl b)
    (v : PParabolic.Space n → ℝ) (hv : v =ᵐ[volume.restrict D] b.toFun)
    (hvcont : ContinuousOn v D) :
    ∃ F : PParabolic.Space n → ℝ,
      F =ᵐ[volume.restrict D] b.toFun ∧ ContinuousOn F (closure D) ∧
      ∀ x ∈ frontier D, F x = g x := by
  classical
  let F : PParabolic.Space n → ℝ := fun x => if x ∈ D then v x else g x
  have hFinside : ∀ x ∈ D, F x = v x := by
    intro x hx
    simp [F, hx]
  have hFoutside : ∀ x ∉ D, F x = g x := by
    intro x hx
    simp [F, hx]
  have hxNot (x : PParabolic.Space n) (hx : x ∈ frontier D) : x ∉ D := by
    intro hxD
    have hxI : x ∈ interior D := by
      simpa only [hD.interior_eq] using hxD
    exact hx.2 hxI
  have hFboundary : ∀ x ∈ frontier D, F x = g x := by
    intro x hx
    simp [F, hxNot x hx]
  have hcontAt (x : PParabolic.Space n) (hxcl : x ∈ closure D) : ContinuousAt F x := by
    by_cases hxD : x ∈ D
    · have hnear : D ∈ 𝓝 x := hD.mem_nhds hxD
      have hEq : F =ᶠ[𝓝 x] v := by
        filter_upwards [hnear] with y hy
        exact hFinside y hy
      have hcontV : ContinuousAt v x := hvcont.continuousAt hnear
      have hcontF : Tendsto F (𝓝 x) (𝓝 (v x)) := hcontV.congr' hEq.symm
      change Tendsto F (𝓝 x) (𝓝 (F x))
      rw [hFinside x hxD]
      exact hcontF
    · have hxfront : x ∈ frontier D := by
        refine ⟨hxcl, ?_⟩
        intro hxI
        exact hxD (interior_subset hxI)
      obtain ⟨F', hF'in, hF'out, hlim⟩ := PParabolic.Dirichlet.Internal.Comparison.poisson_solution_boundary_limit
        hn p hp hp2 D hD hDb hDl g hg b htrace heq v hv hvcont x hxfront
      have hF'eq : F' = F := by
        funext y
        by_cases hyD : y ∈ D
        · rw [hF'in y hyD, hFinside y hyD]
        · rw [hF'out y hyD, hFoutside y hyD]
      rw [hF'eq] at hlim
      change Tendsto F (𝓝 x) (𝓝 (F x))
      rw [hFboundary x hxfront]
      exact hlim
  have hFcont : ContinuousOn F (closure D) := by
    intro x hx
    exact (hcontAt x hx).continuousWithinAt
  have hFeq : F =ᵐ[volume.restrict D] v := by
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    exact hFinside x hx
  exact ⟨F, hFeq.trans hv, hFcont, hFboundary⟩


/-- The Poisson datum, its unique AE class, and the continuous boundary extension. -/
theorem _root_.PParabolic.Dirichlet.Internal.Comparison.exists_continuous_poisson_solution_base {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val) (hp2 : p.val ≠ 2)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (_hDc : IsConnected D)
    (hDb : Bornology.IsBounded D) (hDl : PParabolic.Analysis.HasLipschitzBoundary D)
    (g : PParabolic.Space n → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hreg :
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
            ∀ x ∈ E, ∀ y ∈ E, dist x y < δ → |v x - v y| < ε) ∧
      (∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
        ∀ u : ℕ → PParabolic.Space n × ℝ → ℝ,
        (∀ j, PParabolic.IsWeakSolution p U (u j)) →
        (∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
          ∃ M : ℝ, 0 ≤ M ∧ ∀ j, ∀ᵐ z ∂volume.restrict E, |u j z| ≤ M) →
        ∃ (v : ℕ → PParabolic.Space n × ℝ → ℝ) (f : PParabolic.Space n × ℝ → ℝ) (φ : ℕ → ℕ),
          (∀ j, v j =ᵐ[volume.restrict U] u j ∧
            PParabolic.IsPParabolic p U (v j)) ∧
          StrictMono φ ∧ PParabolic.IsPParabolic p U f ∧
          ∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
            TendstoUniformlyOn (fun j => v (φ j)) f atTop E) ∧
      (∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
        ∀ (v : ℕ → PParabolic.Space n × ℝ → ℝ) (f : PParabolic.Space n × ℝ → ℝ),
        (∀ j, PParabolic.IsPParabolic p U (v j)) →
        (∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
          ∃ M : ℝ, ∀ j, ∀ z ∈ E, |v j z| ≤ M) →
        (∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
          TendstoUniformlyOn v f atTop E) → PParabolic.IsPParabolic p U f)) :
    ∃ b : PParabolic.FunctionSpaces.W1pFunction D p.q, ∃ v : PParabolic.Space n → ℝ,
      PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D g b ∧ PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D hD hDb hDl b ∧
      v =ᵐ[volume.restrict D] b.toFun ∧ ContinuousOn v (closure D) ∧
      (∀ x ∈ frontier D, v x = g x) ∧
      (∀ w : PParabolic.FunctionSpaces.W1pFunction D p.q, PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D g w →
        PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D hD hDb hDl w → w.toFun =ᵐ[volume.restrict D] b.toFun) := by
  obtain ⟨b, htrace, heq, huniq, _htorsion⟩ :=
    PParabolic.Elliptic.Internal.Comparison.poisson_minimizer_prelim hn p D hD hDb hDl g hg
  obtain ⟨v, hv, hvcont⟩ := PParabolic.Dirichlet.Internal.Comparison.exists_continuous_poisson_representative_interior
    hn p hp hp2 D hD hDb hDl g hg b htrace heq hreg
  obtain ⟨vbar, hvbar, hvbarcont, hvbarTrace⟩ := PParabolic.Dirichlet.Internal.Comparison.exists_continuous_poisson_extension
    hn p hp hp2 D hD hDb hDl g hg b htrace heq v hv hvcont
  exact ⟨b, vbar, htrace, heq, hvbar, hvbarcont, hvbarTrace, huniq⟩


/-- A continuous nonnegative boundary trace forces the weak Poisson datum to be nonnegative. -/
private theorem poisson_solution_ae_nonnegative_of_continuous_extension {n : ℕ}
    (p : PParabolic.Exponent) (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hDl : PParabolic.Analysis.HasLipschitzBoundary D) (g : PParabolic.Space n → ℝ) (b : PParabolic.FunctionSpaces.W1pFunction D p.q)
    (heq : PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D hD hDb hDl b)
    (F : PParabolic.Space n → ℝ) (hFae : F =ᵐ[volume.restrict D] b.toFun)
    (hFcont : ContinuousOn F (closure D))
    (hFboundary : ∀ x ∈ frontier D, F x = g x)
    (hboundary : ∀ x ∈ frontier D, 0 ≤ g x) :
    ∀ᵐ x ∂volume.restrict D, 0 ≤ b.toFun x := by
  classical
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let bRep : PParabolic.FunctionSpaces.W1pFunction D p.q := {
    toFun := F
    grad := b.grad
    memLp := MemLp.ae_eq hFae.symm b.memLp
    gradMemLp := b.gradMemLp
    hasWeakGradient := (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := b.hasWeakGradient) hFae.symm (fun _ => EventuallyEq.rfl)) }
  let bn : PParabolic.FunctionSpaces.W1pFunction D p.q := {
    toFun := fun x => -bRep.toFun x
    grad := fun x i => -bRep.grad x i
    memLp := bRep.memLp.neg
    gradMemLp := fun i => (bRep.gradMemLp i).neg
    hasWeakGradient := by
      simpa only [Pi.smul_apply, smul_eq_mul, neg_one_mul] using
        PParabolic.FunctionSpaces.Internal.weakGradient_smul (-1) bRep.hasWeakGradient }
  have hbnCont : ContinuousOn bn.toFun (closure D) := by
    change ContinuousOn (fun x => -F x) (closure D)
    exact hFcont.neg
  have hbnBoundary : ∀ x ∈ frontier D, bn.toFun x ≤ 0 := by
    intro x hx
    change -F x ≤ 0
    rw [hFboundary x hx]
    exact neg_nonpos.mpr (hboundary x hx)
  obtain ⟨z, hzval, hzgrad⟩ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.exists_w10p_positivePart_of_continuous_boundary_nonpos
      p hD hDb bn hbnCont hbnBoundary
  have hzvalAE : z.toW1pFunction.toFun =ᵐ[volume.restrict D]
      (fun x => max (-b.toFun x) 0) := by
    filter_upwards [hFae] with x hx
    rw [hzval]
    change max (-F x) 0 = max (-b.toFun x) 0
    rw [hx]
  have hGz : (fun x => PParabolic.HilbertVec.ofVec (z.toW1pFunction.grad x)) =ᵐ[volume.restrict D]
      (fun x => if b.toFun x < 0 then -PParabolic.HilbertVec.ofVec (b.grad x) else 0) := by
    filter_upwards [hFae] with x hx
    apply PiLp.ext
    intro i
    change z.toW1pFunction.grad x i = _
    rw [hzgrad]
    change (if 0 < bn.toFun x then bn.grad x i else 0) = _
    rw [show bn.toFun x = -F x by rfl,
      show bn.grad x i = -b.grad x i by rfl, hx]
    by_cases hlt : b.toFun x < 0 <;> simp [hlt, PParabolic.HilbertVec.ofVec]
  have hGb : MemLp (fun x => PParabolic.HilbertVec.ofVec (b.grad x)) p.q (volume.restrict D) :=
    MemLp.of_eval_piLp b.gradMemLp
  have hGzLp : MemLp (fun x => PParabolic.HilbertVec.ofVec (z.toW1pFunction.grad x))
      p.q (volume.restrict D) := MemLp.of_eval_piLp z.toW1pFunction.gradMemLp
  let f : PParabolic.Space n → ℝ := fun x =>
    -inner ℝ (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (b.grad x)))
      (PParabolic.HilbertVec.ofVec (z.toW1pFunction.grad x))
  have hfi : Integrable f (volume.restrict D) := by
    exact (PParabolic.Equation.Internal.integrable_pFlux_inner p hGb hGzLp).neg
  have hzero : (∫ x in D, f x) = -(∫ x in D, z.toW1pFunction.toFun x) := by
    dsimp [f]
    rw [integral_neg, heq z]
  have hself (u : PParabolic.HilbertVec n) :
      0 ≤ inner ℝ (PParabolic.Equation.pFlux p u) u := by
    rw [PParabolic.Equation.pFlux, real_inner_smul_left]
    have hnormsq : 0 ≤ inner ℝ u u := by
      rw [real_inner_self_eq_norm_sq]
      exact sq_nonneg _
    exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hnormsq
  have hpos : ∀ᵐ x ∂volume.restrict D, 0 ≤ f x := by
    filter_upwards [hGz] with x hx
    dsimp [f]
    rw [hx]
    by_cases hlt : b.toFun x < 0
    · rw [if_pos hlt]
      simp only [inner_neg_right, neg_neg]
      exact hself (PParabolic.HilbertVec.ofVec (b.grad x))
    · rw [if_neg hlt]
      simp
  have hzpos : ∀ᵐ x ∂volume.restrict D, 0 ≤ z.toW1pFunction.toFun x := by
    filter_upwards [hzvalAE] with x hx
    rw [hx]
    exact le_max_right _ _
  have hzint : Integrable z.toW1pFunction.toFun (volume.restrict D) :=
    z.toW1pFunction.memLp.integrable (show 1 ≤ p.q from Fact.out)
  have hfnonneg := integral_nonneg_of_ae hpos
  have hznonneg := integral_nonneg_of_ae hzpos
  have hzintegral : (∫ x in D, z.toW1pFunction.toFun x) = 0 := by
    linarith [hzero, hfnonneg, hznonneg]
  have hzae := (integral_eq_zero_iff_of_nonneg_ae hzpos hzint).mp hzintegral
  filter_upwards [hzvalAE, hzae] with x hx hz
  have hle : -b.toFun x ≤ 0 := by
    calc
      -b.toFun x ≤ max (-b.toFun x) 0 := le_max_left _ _
      _ = z.toW1pFunction.toFun x := by rw [← hx]
      _ = 0 := hz
  linarith

/-- The closure extension is nonnegative once its continuous boundary values are. -/
theorem _root_.PParabolic.Dirichlet.Internal.Comparison.poisson_extension_nonnegative_on_closure {n : ℕ}
    (p : PParabolic.Exponent) (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hDl : PParabolic.Analysis.HasLipschitzBoundary D) (g : PParabolic.Space n → ℝ) (b : PParabolic.FunctionSpaces.W1pFunction D p.q)
    (heq : PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D hD hDb hDl b)
    (F : PParabolic.Space n → ℝ) (hFae : F =ᵐ[volume.restrict D] b.toFun)
    (hFcont : ContinuousOn F (closure D))
    (hFboundary : ∀ x ∈ frontier D, F x = g x)
    (hboundary : ∀ x ∈ frontier D, 0 ≤ g x) :
    ∀ x ∈ closure D, 0 ≤ F x := by
  have hbaenonneg := Wiener.Comparison.poisson_solution_ae_nonnegative_of_continuous_extension
    p D hD hDb hDl g b heq F hFae hFcont hFboundary hboundary
  have hFnonneg : (fun _ : PParabolic.Space n => 0) ≤ᵐ[volume.restrict D] F := by
    filter_upwards [hbaenonneg, hFae] with x hx hb
    rw [hb]
    exact hx
  have hFpoint := PParabolic.Dirichlet.Internal.Comparison.continuous_ae_order_on_open_spatial D hD
    (fun _ : PParabolic.Space n => 0) F continuousOn_const (hFcont.mono subset_closure) hFnonneg
  intro x hx
  by_cases hxD : x ∈ D
  · exact hFpoint x hxD
  · have hxfront : x ∈ frontier D := by
      refine ⟨hx, ?_⟩
      intro hxI
      exact hxD (interior_subset hxI)
    rw [hFboundary x hxfront]
    exact hboundary x hxfront

end Wiener.Comparison
end
