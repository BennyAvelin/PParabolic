/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.Euclidean
public import PParabolic.Analysis.Exponent
public import PParabolic.Equation.Operator.Euler.Equation
public import PParabolic.Equation.Weak.Basic.Definitions
public import PParabolic.Equation.Weak.RawOpen
public import PParabolic.Analysis.TestFunctions.SmoothTest
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import PParabolic.Regularity.WeakConvergence.BoundedSupersolutionLimit
import PParabolic.Regularity.Continuity.LocalMonotoneCauchy
import PParabolic.Regularity.Continuity.LocalSourceBounds
import PParabolic.Regularity.Continuity.LocalFluxBound
import PParabolic.Regularity.Continuity.Argument.LocalDifferenceFluxBound
import PParabolic.Equation.Operator.Flux.Singular
import PParabolic.Existence.HomogeneousReplacement.Degenerate.ShiftedDualProfileSource
import PParabolic.Regularity.Continuity.Argument.LocalCutoffIdentity
import PParabolic.Equation.Weak.WeakMinLimit


@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open Topology
open scoped ENNReal ContDiff Topology
open Wiener.LocalEnergy.Weak

namespace Wiener.Resolutivity.Argument
private theorem localLp_limit_eq_measure_limit
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [CompleteSpace E]
    {μ : Measure α} (p : PParabolic.Exponent) [IsFiniteMeasure μ]
    (f : ℕ → α → E) (g : α → E)
    (hf : ∀ j, MemLp (f j) p.q μ)
    (hCauchy : Tendsto
      (fun ij : ℕ × ℕ => (eLpNorm (fun x => f ij.1 x - f ij.2 x) p.q μ).toReal)
      (atTop ×ˢ atTop) (𝓝 0))
    (hmeasure : TendstoInMeasure μ f atTop g) :
    MemLp g p.q μ ∧
      Tendsto (fun j => eLpNorm (fun x => f j x - g x) p.q μ) atTop (𝓝 0) := by
  let F : ℕ → Lp E p.q μ := fun j => (hf j).toLp (f j)
  have hdist : Tendsto (fun ij : ℕ × ℕ => dist (F ij.1) (F ij.2))
      (atTop ×ˢ atTop) (𝓝 0) := by
    apply hCauchy.congr'
    filter_upwards with ij
    rw [dist_edist]
    exact (congrArg ENNReal.toReal
      (Lp.edist_toLp_toLp (f ij.1) (f ij.2) (hf ij.1) (hf ij.2)).symm)
  have hFcauchy : CauchySeq F := by
    apply (cauchySeq_iff_tendsto_dist_atTop_0).2
    rw [← Filter.prod_atTop_atTop_eq]
    exact hdist
  obtain ⟨F_lim, hF⟩ := cauchySeq_tendsto_of_complete hFcauchy
  have hstrongLp : Tendsto
      (fun j => eLpNorm (fun x => (F j : α → E) x - (↑F_lim : α → E) x) p.q μ)
      atTop (𝓝 0) := by
    exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm' F F_lim).mp hF
  have hstrong : Tendsto
      (fun j => eLpNorm (fun x => f j x - (↑F_lim : α → E) x) p.q μ)
      atTop (𝓝 0) := by
    apply hstrongLp.congr'
    filter_upwards with j
    exact eLpNorm_congr_ae ((hf j).coeFn_toLp.sub EventuallyEq.rfl)
  have hmeasureF : TendstoInMeasure μ f atTop (↑F_lim : α → E) :=
    tendstoInMeasure_of_tendsto_eLpNorm p.q_ne_zero
      (fun j => (hf j).1) (Lp.aestronglyMeasurable F_lim) hstrong
  have hEq : g =ᵐ[μ] (↑F_lim : α → E) := tendstoInMeasure_ae_unique hmeasure hmeasureF
  have hF_lim : MemLp (↑F_lim : α → E) p.q μ := Lp.memLp F_lim
  refine ⟨(memLp_congr_ae hEq.symm).mp hF_lim, ?_⟩
  apply hstrong.congr'
  filter_upwards with j
  exact eLpNorm_congr_ae (EventuallyEq.rfl.sub hEq.symm)

/-- Strong local `L^p` Cauchy convergence gives Cauchy convergence in measure
on the same compact set. -/
private theorem localLp_cauchy_inMeasure {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} (p : PParabolic.Exponent)
    (f : ℕ → α → E) (hf : ∀ j, MemLp (f j) p.q μ)
    (hCauchy : Tendsto
      (fun ij : ℕ × ℕ => (eLpNorm (fun x => f ij.1 x - f ij.2 x) p.q μ).toReal)
      (atTop ×ˢ atTop) (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun ij : ℕ × ℕ => μ {x | ε ≤ ‖f ij.1 x - f ij.2 x‖})
        (atTop ×ˢ atTop) (𝓝 0) := by
  have hnorm (ij : ℕ × ℕ) :
      eLpNorm (fun x => f ij.1 x - f ij.2 x) p.q μ ≠ ⊤ :=
    ((hf ij.1).sub (hf ij.2)).eLpNorm_ne_top
  have hENNreal : Tendsto
      (fun ij : ℕ × ℕ => ENNReal.ofReal
        (eLpNorm (fun x => f ij.1 x - f ij.2 x) p.q μ).toReal)
      (atTop ×ˢ atTop) (𝓝 0) := by
    have h := (ENNReal.continuous_ofReal.tendsto 0).comp hCauchy
    simpa only [ENNReal.ofReal_zero, Function.comp_def] using h
  have hENN : Tendsto
      (fun ij : ℕ × ℕ => eLpNorm (fun x => f ij.1 x - f ij.2 x) p.q μ)
      (atTop ×ˢ atTop) (𝓝 0) := by
    apply hENNreal.congr'
    filter_upwards with ij
    exact (ENNReal.ofReal_toReal (hnorm ij))
  let d : ℕ × ℕ → α → E := fun ij x => f ij.1 x - f ij.2 x
  have hzero : Tendsto (fun ij : ℕ × ℕ => eLpNorm
      (d ij - fun _ : α => (0 : E)) p.q μ)
      (atTop ×ˢ atTop) (𝓝 0) := by
    apply hENN.congr'
    filter_upwards with ij
    apply eLpNorm_congr_ae
    filter_upwards with x
    simp [d]
  have hmeasure : TendstoInMeasure μ d
      (atTop ×ˢ atTop) (fun _ => (0 : E)) :=
    MeasureTheory.tendstoInMeasure_of_tendsto_eLpNorm
      (p := p.q) p.q_ne_zero
      (fun ij => ((hf ij.1).sub (hf ij.2)).1) aestronglyMeasurable_const
      hzero
  intro ε hε
  simpa only [d, sub_zero] using (tendstoInMeasure_iff_norm.mp hmeasure ε hε)

/-- Local gradient Cauchy estimates on every compact set glue to one
measurable field, and the sequence converges strongly in `L^p` to that field
on every compact subset of the open domain. -/
private theorem exists_global_strong_localLp_limit_of_cauchy {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (f : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hbound : ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ U →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ j, MemLp (f j) p.q (volume.restrict K) ∧
        eLpNorm (f j) p.q (volume.restrict K) ≤ ENNReal.ofReal C)
    (hCauchy : ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ U →
      Tendsto (fun ij : ℕ × ℕ =>
        (eLpNorm (fun z => f ij.1 z - f ij.2 z) p.q (volume.restrict K)).toReal)
        (atTop ×ˢ atTop) (𝓝 0)) :
    ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      AEStronglyMeasurable H (volume.restrict U) ∧
      ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ U →
        MemLp H p.q (volume.restrict K) ∧
        Tendsto (fun j => eLpNorm (fun z => f j z-H z) p.q (volume.restrict K))
          atTop (𝓝 0) := by
  have hmeasure (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K) (hKU : K ⊆ U) :
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun ij : ℕ × ℕ => (volume.restrict K)
          {z | ε ≤ ‖f ij.1 z-f ij.2 z‖}) atTop (𝓝 0) := by
    obtain ⟨_, _, hmem⟩ := hbound K hK hKU
    intro ε hε
    rw [← Filter.prod_atTop_atTop_eq]
    exact localLp_cauchy_inMeasure p f (fun j => (hmem j).1)
      (hCauchy K hK hKU) ε hε
  obtain ⟨H, hHm, hglobal⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_global_limit_of_compact_cauchy
      p U hU f hbound hmeasure
  refine ⟨H, hHm, ?_⟩
  intro K hK hKU
  let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict K
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  obtain ⟨_, hstrong⟩ := localLp_limit_eq_measure_limit p f H
    (fun j => (hbound K hK hKU).choose_spec.2 j |>.1)
    (hCauchy K hK hKU) (hglobal K hK hKU).2.2
  exact ⟨(hglobal K hK hKU).1, hstrong⟩

/-- Strong local convergence of values and gradients passes the genuine
spatial weak-gradient identity to the limit on each compact cylinder. -/
private theorem limit_gradient_is_distributional_on_cylinder {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (hDb : Bornology.IsBounded D) (a b : ℝ) (_hab : a < b)
    (v : ℕ → PParabolic.Space n × ℝ → ℝ) (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (u : PParabolic.Space n × ℝ → ℝ) (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (henergy : ∀ j, PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b (v j) (G j))
    (hu : MemLp u p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b))
    (hH : MemLp H p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b))
    (hvl : Tendsto (fun j => eLpNorm (fun z => v j z-u z) p.q
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)) atTop (𝓝 0))
    (hgl : Tendsto (fun j => eLpNorm (fun z => G j z-H z) p.q
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)) atTop (𝓝 0)) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u H := by
  let μD : Measure (PParabolic.Space n) := volume.restrict D
  let ν : Measure ℝ := volume.restrict (Set.Ioo a b)
  let : IsFiniteMeasure μD := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
  let : IsFiniteMeasure μ := by
    dsimp [μ, PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, μD, ν]
    infer_instance
  have hgl1 : Tendsto (fun j => eLpNorm (fun z => G j z-H z) 1 μ)
      atTop (𝓝 0) :=
    PParabolic.Analysis.Internal.LocalEnergy.Weak.tendsto_eLpNorm_one_of_finite_exponent μ p G H
      (fun j => (henergy j).gradient_memLp) hH hgl
  exact PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.of_valueLp_gradientL1_limit
    p D hDb a b v G u H henergy hu hH hvl hgl1

/-- A weak shifted equation that holds eventually for each fixed smooth test
passes to the limit under local strong value and flux convergence. -/
private theorem pass_eventual_shifted_equation_to_limit {α : Type*}
    [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {n : ℕ}
    (p : PParabolic.Exponent) (vk : ℕ → α → ℝ) (v : α → ℝ)
    (Fk : ℕ → α → PParabolic.HilbertVec n) (F : α → PParabolic.HilbertVec n)
    (ψt : α → ℝ) (ψx : α → PParabolic.HilbertVec n) (rψ : α → ℝ)
    (hvk : ∀ j, MemLp (vk j) p.q μ) (hv : MemLp v p.q μ)
    (hvl : Tendsto (fun j => eLpNorm (fun x => vk j x-v x) p.q μ) atTop (𝓝 0))
    (hFk : ∀ j, MemLp (Fk j) p.dual.q μ) (hF : MemLp F p.dual.q μ)
    (hFl : Tendsto (fun j => eLpNorm (fun x => Fk j x-F x) p.dual.q μ)
      atTop (𝓝 0))
    (hψt : MemLp ψt ∞ μ) (hψx : MemLp ψx p.q μ)
    (hrψ : Integrable rψ μ)
    (hweak : ∀ᶠ j in atTop,
      Integrable (fun x => -vk j x * ψt x + inner ℝ (Fk j x) (ψx x)) μ ∧
      (∫ x, -vk j x * ψt x + inner ℝ (Fk j x) (ψx x) ∂μ) = ∫ x, rψ x ∂μ) :
    Integrable rψ μ ∧
      (∫ x, -v x * ψt x + inner ℝ (F x) (ψx x) ∂μ) = ∫ x, rψ x ∂μ := by
  refine ⟨hrψ, ?_⟩
  have hvI : ∀ j, Integrable (vk j) μ := fun j => (hvk j).integrable p.q_one_lt.le
  have hvIlim : Integrable v μ := hv.integrable p.q_one_lt.le
  have hvl1 : Tendsto (fun j => eLpNorm (fun x => vk j x-v x) 1 μ)
      atTop (𝓝 0) :=
    PParabolic.Analysis.Internal.LocalEnergy.Weak.tendsto_eLpNorm_one_of_finite_exponent μ p vk v hvk hv hvl
  have htime := PParabolic.Regularity.Internal.LocalEnergy.Weak.tendsto_integral_inner_of_eLpNorm_one_sub
    μ vk v (fun x => -ψt x) hvI hvIlim hψt.neg hvl1
  have hψxt : Tendsto (fun j : ℕ => eLpNorm
      (fun x => ψx x-ψx x) p.q μ) atTop (𝓝 0) := by
    have heq : (fun j : ℕ => eLpNorm (fun x => ψx x-ψx x) p.q μ) =
        fun _ => (0 : ℝ≥0∞) := by
      funext j
      rw [show (fun x => ψx x-ψx x) = (0 : α → PParabolic.HilbertVec n) by
        funext x; simp, eLpNorm_zero]
    rw [heq]
    exact tendsto_const_nhds
  have hflux := PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.tendsto_integral_dual_inner_of_eLpNorm
    p hF hψx (Filter.Eventually.of_forall fun j => ⟨hFk j, hψx⟩)
    hFl hψxt
  have hfluxI (j : ℕ) : Integrable (fun x => inner ℝ (Fk j x) (ψx x)) μ :=
    PParabolic.Analysis.Internal.integrable_dual_inner p (hFk j) hψx
  have hfluxILim : Integrable (fun x => inner ℝ (F x) (ψx x)) μ :=
    PParabolic.Analysis.Internal.integrable_dual_inner p hF hψx
  have hsum : Tendsto
      (fun j => (∫ x, inner ℝ (vk j x) (-ψt x) ∂μ) +
        ∫ x, inner ℝ (Fk j x) (ψx x) ∂μ)
      atTop (𝓝 ((∫ x, inner ℝ (v x) (-ψt x) ∂μ) +
        ∫ x, inner ℝ (F x) (ψx x) ∂μ)) := htime.2.2.add hflux
  have hsource : (fun j => ∫ x,
      -vk j x * ψt x + inner ℝ (Fk j x) (ψx x) ∂μ) =ᶠ[atTop]
      fun _ => ∫ x, rψ x ∂μ := hweak.mono fun j hj => hj.2
  have hsum' : Tendsto
      (fun j => ∫ x, -vk j x * ψt x + inner ℝ (Fk j x) (ψx x) ∂μ)
      atTop (𝓝 ((∫ x, inner ℝ (v x) (-ψt x) ∂μ) +
        ∫ x, inner ℝ (F x) (ψx x) ∂μ)) := by
    apply hsum.congr'
    filter_upwards with j
    rw [← integral_add (htime.1 j) (hfluxI j)]
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  have hconst : Tendsto
      (fun j => ∫ x, -vk j x * ψt x + inner ℝ (Fk j x) (ψx x) ∂μ)
      atTop (𝓝 (∫ x, rψ x ∂μ)) := by
    apply tendsto_const_nhds.congr'
    exact hsource.symm
  have hlimEq : (∫ x, inner ℝ (v x) (-ψt x) ∂μ) +
      ∫ x, inner ℝ (F x) (ψx x) ∂μ = ∫ x, rψ x ∂μ :=
    tendsto_nhds_unique hsum' hconst
  have htimeInt : Integrable (fun x => inner ℝ (v x) (-ψt x)) μ := htime.2.1
  have hfluxInt : Integrable (fun x => inner ℝ (F x) (ψx x)) μ := hfluxILim
  calc
    _ = (∫ x, inner ℝ (v x) (-ψt x) ∂μ) +
        ∫ x, inner ℝ (F x) (ψx x) ∂μ := by
      rw [← integral_add htimeInt hfluxInt]
      apply integral_congr_ae
      filter_upwards [] with x
      simp only [RCLike.inner_apply, conj_trivial]
      ring
    _ = _ := hlimEq

private theorem pFluxLp_sub_singular_local {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) (hp : p.val ≤ 2)
    (u v : Lp (PParabolic.HilbertVec n) p.q μ) :
    ‖PParabolic.Equation.Internal.pFluxLp p u - PParabolic.Equation.Internal.pFluxLp p v‖ ≤
      (2 : ℝ) ^ (2 - p.val) * ‖u - v‖ ^ (p.val - 1) := by
  let E : Lp (PParabolic.HilbertVec n) p.dual.q μ := PParabolic.Equation.Internal.pFluxLp p u - PParabolic.Equation.Internal.pFluxLp p v
  let d : Lp (PParabolic.HilbertVec n) p.q μ := u - v
  let g : α → ℝ := fun x => ‖d x‖ ^ (p.val - 1)
  have hpoint : ∀ᵐ x ∂μ,
      ‖E x‖ ≤ (2 : ℝ) ^ (2 - p.val) * ‖g x‖ := by
    filter_upwards [PParabolic.Equation.Internal.coeFn_pFluxLp p u, PParabolic.Equation.Internal.coeFn_pFluxLp p v,
      Lp.coeFn_sub (PParabolic.Equation.Internal.pFluxLp p u) (PParabolic.Equation.Internal.pFluxLp p v),
      Lp.coeFn_sub u v] with x hu hv hEsub hd
    have h' := PParabolic.Equation.Internal.singular_flux_holder p hp (n := n) hn
      (0 : NNReal) (u x) (v x)
    have h : ‖PParabolic.Equation.pFlux p (u x) - PParabolic.Equation.pFlux p (v x)‖ ≤
        (2 : ℝ) ^ (2 - p.val) * ‖u x - v x‖ ^ (p.val - 1) := by
      simpa only [PParabolic.Equation.Internal.regularizedFlux_zero_parameter] using h'
    have hE : E x = PParabolic.Equation.pFlux p (u x) - PParabolic.Equation.pFlux p (v x) := by
      dsimp [E]
      calc
        _ = (PParabolic.Equation.Internal.pFluxLp p u) x - (PParabolic.Equation.Internal.pFluxLp p v) x := hEsub
        _ = _ := by rw [hu, hv]
    have hd' : d x = u x - v x := by
      simpa only [Pi.sub_apply] using hd
    have hg : ‖g x‖ = ‖d x‖ ^ (p.val - 1) := by
      dsimp [g]
      exact Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
    calc
      ‖E x‖ = ‖PParabolic.Equation.pFlux p (u x) - PParabolic.Equation.pFlux p (v x)‖ := congrArg norm hE
      _ ≤ (2 : ℝ) ^ (2 - p.val) * ‖u x - v x‖ ^ (p.val - 1) := h
      _ = (2 : ℝ) ^ (2 - p.val) * ‖d x‖ ^ (p.val - 1) := by rw [← hd']
      _ = (2 : ℝ) ^ (2 - p.val) * ‖g x‖ := by rw [hg]
  have hsmall := eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (f := fun x => E x) (g := g) (c := (2 : ℝ) ^ (2 - p.val)) hpoint p.dual.q
  have hqpos : 0 < p.val - 1 := sub_pos.mpr p.one_lt
  have hexp : p.dual.q * ENNReal.ofReal (p.val - 1) = p.q := by
    rw [PParabolic.Exponent.dual_q, PParabolic.Exponent.q,
      ← ENNReal.ofReal_mul (le_of_lt (lt_trans zero_lt_one p.one_lt_conjugate))]
    congr 1
    dsimp [PParabolic.Exponent.conjugate]
    field_simp [ne_of_gt hqpos]
  have hpow := eLpNorm_norm_rpow (p := p.dual.q) (μ := μ) d hqpos
  rw [hexp] at hpow
  have hsmall' : (eLpNorm g p.dual.q μ).toReal ≤ ‖d‖ ^ (p.val - 1) := by
    rw [hpow, ← ENNReal.toReal_rpow, Lp.norm_def]
  have hEtop : eLpNorm E p.dual.q μ ≠ ⊤ := (Lp.memLp E).eLpNorm_ne_top
  have hgtop : eLpNorm g p.dual.q μ ≠ ⊤ := by
    rw [hpow]
    exact ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr p.one_lt.le)
      ((Lp.memLp d).eLpNorm_ne_top)
  have hsmalltop : ENNReal.ofReal ((eLpNorm E p.dual.q μ).toReal) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (2 - p.val)) * eLpNorm g p.dual.q μ := by
    rw [ENNReal.ofReal_toReal hEtop]
    exact hsmall
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hgtop) hsmalltop
  have hc : 0 ≤ (2 : ℝ) ^ (2 - p.val) := Real.rpow_nonneg (by norm_num) _
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at hreal
  rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg] at hreal
  rw [← Lp.norm_def E] at hreal
  calc
    ‖E‖ ≤ (2 : ℝ) ^ (2 - p.val) * (eLpNorm g p.dual.q μ).toReal := hreal
    _ ≤ (2 : ℝ) ^ (2 - p.val) * ‖d‖ ^ (p.val - 1) :=
      mul_le_mul_of_nonneg_left hsmall' hc

private theorem continuous_pFluxLp_singular {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) (hp : p.val ≤ 2) :
    Continuous (PParabolic.Equation.Internal.pFluxLp (μ := μ) (n := n) p) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hdist : Tendsto (fun v : Lp (PParabolic.HilbertVec n) p.q μ => ‖v-u‖)
      (𝓝 u) (𝓝 0) := by
    have hsub : Tendsto (fun v : Lp (PParabolic.HilbertVec n) p.q μ => v-u)
        (𝓝 u) (𝓝 0) := by
      simpa using (tendsto_id : Tendsto id (𝓝 u) (𝓝 u)).sub_const u
    simpa only [norm_zero] using hsub.norm
  have hpw : Tendsto
      (fun v : Lp (PParabolic.HilbertVec n) p.q μ => (2 : ℝ) ^ (2-p.val) * ‖v-u‖ ^ (p.val-1))
      (𝓝 u) (𝓝 0) := by
    have hpow := hdist.rpow_const (Or.inr (sub_pos.mpr p.one_lt).le)
    simpa only [Real.zero_rpow (sub_pos.mpr p.one_lt).ne', mul_zero] using
      hpow.const_mul ((2 : ℝ) ^ (2-p.val))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpw
    (fun _ => norm_nonneg _)
  intro v
  exact pFluxLp_sub_singular_local hn p hp v u

private theorem continuous_pFluxLp_all {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) :
    Continuous (PParabolic.Equation.Internal.pFluxLp (μ := μ) (n := n) p) := by
  by_cases hp : p.val ≤ 2
  · exact continuous_pFluxLp_singular hn p hp
  · have hp' : 2 < p.val := lt_of_not_ge hp
    exact PParabolic.Existence.Internal.Replacement.continuous_pFluxLp_source p hp'

/-- Strong local convergence of the gradients gives strong local convergence of
the shifted p-flux for every exponent. -/
private theorem shifted_flux_tendsto_of_gradient_tendsto
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {n : ℕ}
    (hn : 1 ≤ n) (p : PParabolic.Exponent) (a : α → PParabolic.HilbertVec n)
    (g : ℕ → α → PParabolic.HilbertVec n) (G : α → PParabolic.HilbertVec n)
    (ha : MemLp a p.q μ) (hg : ∀ j, MemLp (g j) p.q μ) (hG : MemLp G p.q μ)
    (hgrad : Tendsto (fun j => eLpNorm (fun x => g j x-G x) p.q μ)
      atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm
      (fun x => PParabolic.Equation.pFlux p (a x+g j x)-PParabolic.Equation.pFlux p (a x+G x)) p.dual.q μ)
      atTop (𝓝 0) := by
  let f : ℕ → α → PParabolic.HilbertVec n := fun j x => a x+g j x
  let fLim : α → PParabolic.HilbertVec n := fun x => a x+G x
  have hf : ∀ j, MemLp (f j) p.q μ := fun j => ha.add (hg j)
  have hfLim : MemLp fLim p.q μ := ha.add hG
  have harg : Tendsto
      (fun j => eLpNorm (fun x => f j x-fLim x) p.q μ) atTop (𝓝 0) := by
    apply hgrad.congr'
    filter_upwards with j
    exact eLpNorm_congr_ae (Eventually.of_forall fun x => by simp [f, fLim])
  let F : ℕ → Lp (PParabolic.HilbertVec n) p.q μ := fun j => (hf j).toLp (f j)
  let FLim : Lp (PParabolic.HilbertVec n) p.q μ := hfLim.toLp fLim
  have hF : Tendsto F atTop (𝓝 FLim) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm' F FLim).2 (by
      apply harg.congr'
      filter_upwards with j
      exact eLpNorm_congr_ae ((hf j).coeFn_toLp.sub hfLim.coeFn_toLp).symm)
  have hflux : Tendsto (fun j => PParabolic.Equation.Internal.pFluxLp p (F j)) atTop
      (𝓝 (PParabolic.Equation.Internal.pFluxLp p FLim)) :=
    (continuous_pFluxLp_all hn p).continuousAt.tendsto.comp hF
  have hfluxNorm : Tendsto (fun j => eLpNorm
      (fun x => (PParabolic.Equation.Internal.pFluxLp p (F j)) x - (PParabolic.Equation.Internal.pFluxLp p FLim) x)
      p.dual.q μ) atTop (𝓝 0) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun j => PParabolic.Equation.Internal.pFluxLp p (F j))
      (PParabolic.Equation.Internal.pFluxLp p FLim)).mp hflux
  have hactual (j : ℕ) :
      (fun x => (PParabolic.Equation.Internal.pFluxLp p (F j)) x - (PParabolic.Equation.Internal.pFluxLp p FLim) x) =ᵐ[μ]
        (fun x => PParabolic.Equation.pFlux p (a x+g j x)-PParabolic.Equation.pFlux p (a x+G x)) := by
    filter_upwards [PParabolic.Equation.Internal.coeFn_pFluxLp p (F j), PParabolic.Equation.Internal.coeFn_pFluxLp p FLim,
      (hf j).coeFn_toLp, hfLim.coeFn_toLp] with x hj hLim hx hxLim
    change (F j) x = a x+g j x at hx
    change FLim x = a x+G x at hxLim
    rw [hj, hLim, hx, hxLim]
  apply hfluxNorm.congr'
  filter_upwards with j
  exact eLpNorm_congr_ae (hactual j)

/-- Assuming `hB` bounds the original gradient sequence in `Lᵖ`, the pairwise shifted
fluxes have a common `Lᵖ′` bound when `p > 2`. -/
private theorem shifted_flux_pairwise_uniform_bound_B10
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {n : ℕ}
    (p : PParabolic.Exponent) (hp : 2 < p.val)
    (a : Lp (PParabolic.HilbertVec n) p.q μ) (g : ℕ → Lp (PParabolic.HilbertVec n) p.q μ)
    (B : ℝ) (hB : ∀ k, ‖g k‖ ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k l,
      ‖PParabolic.Equation.Internal.pFluxLp p (a+g k)-PParabolic.Equation.Internal.pFluxLp p (a+g l)‖ ≤ C ∧
      (∀ᵐ x ∂μ,
        ‖PParabolic.Equation.pFlux p (a x+g k x)-PParabolic.Equation.pFlux p (a x+g l x)‖ ≤
          (p.val-1)*‖g k x‖*(‖a x‖+‖g k x‖)^(p.val-2) +
          (p.val-1)*‖g l x‖*(‖a x‖+‖g l x‖)^(p.val-2)) := by
  obtain ⟨C,hC,hbound⟩ := PParabolic.Regularity.Internal.Resolutivity.local_difference_flux_uniform p hp a g B hB
  refine ⟨C,hC,fun k l => ⟨(hbound k l).1, ?_⟩⟩
  filter_upwards [(hbound k l).2] with x hx
  exact hx.2

/-- On a cylinder where the original shifted equations hold for every test
after one common index, the source time-mollification theorem yields the
cutoff identity for every pair on that tail. -/
private theorem source_cutoff_identity_for_eventual_equations {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {U C C' : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    (hC : IsCompact C) (hC' : IsCompact C') (hCC' : C ⊆ C') (hC'U : C' ⊆ U)
    {h0 : ℝ} (hh0 : 0 < h0)
    (hbuffer : ∀ z ∈ C, ∀ t : ℝ, |t| ≤ h0 → (z.1,z.2-t) ∈ C')
    {κ : ℝ → ℝ} (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hcκ : HasCompactSupport κ)
    (hκs : tsupport κ ⊆ Icc (-1) 1) (hκn : ∀ t, 0 ≤ κ t) (hκi : ∫ t, κ t = 1)
    (a : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (r : PParabolic.Space n × ℝ → ℝ)
    (v : ℕ → PParabolic.Space n × ℝ → ℝ) (g : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (N : ℕ)
    (henergy : ∀ k, PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U (v k) (g k))
    (ha : MemLp a p.q (volume.restrict C'))
    (hv₂ : ∀ k, MemLp (v k) 2 (volume.restrict C'))
    (hweak : ∀ k, N ≤ k → ∀ ψ : PParabolic.Analysis.smoothTestSubmodule U,
      Integrable (fun z => -v k z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z +
        inner ℝ (PParabolic.Equation.pFlux p (a z + g k z) - PParabolic.Equation.pFlux p (a z))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z)) (volume.restrict U) ∧
      Integrable (fun z => r z * ψ.val z) (volume.restrict U) ∧
      (∫ z in U, -v k z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z +
        inner ℝ (PParabolic.Equation.pFlux p (a z + g k z) - PParabolic.Equation.pFlux p (a z))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z)) =
        (∫ z in U, r z * ψ.val z))
    (η : PParabolic.Analysis.smoothTestSubmodule (interior C)) :
    ∀ i j, N ≤ i → N ≤ j →
      (∫ z in C, η.val z ^ 2 * inner ℝ
        (PParabolic.Equation.pFlux p (a z + g i z) - PParabolic.Equation.pFlux p (a z + g j z))
        (g i z - g j z)) =
      (∫ z in C, η.val z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val z *
        (v i z - v j z) ^ 2) -
      2 * (∫ z in C, η.val z * (v i z - v j z) *
        inner ℝ (PParabolic.Equation.pFlux p (a z + g i z) - PParabolic.Equation.pFlux p (a z + g j z))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val z)) := by
  intro i j hi hj
  have hweak₁ := hweak i hi
  have hweak₂ := hweak j hj
  have hid := PParabolic.Regularity.Internal.Resolutivity.Argument.source_local_cutoff_identity hn p hU hC hC' hCC' hC'U hh0 hbuffer
    hκ hcκ hκs hκn hκi
    (a := a) (u₁ := v i) (u₂ := v j) (g₁ := g i) (g₂ := g j)
    (F₁ := fun z => PParabolic.Equation.pFlux p (a z + g i z) - PParabolic.Equation.pFlux p (a z))
    (F₂ := fun z => PParabolic.Equation.pFlux p (a z + g j z) - PParabolic.Equation.pFlux p (a z))
    (r := r) (by intro z; rfl) (by intro z; rfl)
    (henergy i) (henergy j) ha (hv₂ i) (hv₂ j) hweak₁ hweak₂ η
  simpa only [sub_sub_sub_cancel_right] using hid

private theorem integral_compact_support_set_eq {n : ℕ}
    {K U : Set (PParabolic.Space n × ℝ)} (hKU : K ⊆ U) (f : PParabolic.Space n × ℝ → ℝ)
    (hzero : ∀ z, z ∉ K → f z = 0) :
    (∫ z in U, f z ∂volume) = ∫ z in K, f z ∂volume := by
  calc
    (∫ z in U, f z ∂volume) = ∫ z, f z ∂volume :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) (fun z hz =>
        hzero z (fun hzk => hz (hKU hzk)))
    _ = ∫ z in K, f z ∂volume :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) hzero).symm

private theorem integral_volume_eq_restrict_of_supported {n : ℕ}
    {K : Set (PParabolic.Space n × ℝ)} (hK : MeasurableSet K)
    (f : PParabolic.Space n × ℝ → ℝ) (hzero : ∀ z, z ∉ K → f z = 0)
    (hf : Integrable f (volume.restrict K)) :
    (∫ z, f z ∂volume) = ∫ z, f z ∂(volume.restrict K) := by
  let μc := volume.restrict Kᶜ
  have hzeroAE : f =ᵐ[μc] (fun _ => (0 : ℝ)) := by
    filter_upwards [ae_restrict_mem hK.compl] with z hz
    exact hzero z hz
  have hfc : Integrable f μc := by
    exact (integrable_zero (PParabolic.Space n × ℝ) ℝ μc :
      Integrable (0 : PParabolic.Space n × ℝ → ℝ) μc).congr
      hzeroAE.symm
  have hfcint : (∫ z, f z ∂μc) = 0 := by
    rw [integral_congr_ae hzeroAE]
    simp
  have hdecomp : volume.restrict K + volume.restrict Kᶜ = volume :=
    Measure.restrict_add_restrict_compl hK
  calc
    (∫ z, f z ∂volume) = ∫ z, f z ∂(volume.restrict K + μc) :=
      congrArg (fun μ => ∫ z, f z ∂μ) hdecomp.symm
    _ = (∫ z, f z ∂(volume.restrict K)) + ∫ z, f z ∂μc :=
      integral_add_measure hf hfc
    _ = ∫ z, f z ∂(volume.restrict K) := by rw [hfcint, add_zero]

private theorem testTimeDerivative_eq_zero_of_notMem_tsupport {n : ℕ}
    (φ : PParabolic.Space n × ℝ → ℝ) {z : PParabolic.Space n × ℝ}
    (hz : z ∉ tsupport φ) : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z = 0 := by
  have hfd := fderiv_of_notMem_tsupport ℝ hz
  simp [PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative, hfd]

private theorem testSpatialGradient_eq_zero_of_notMem_tsupport_private {n : ℕ}
    (φ : PParabolic.Space n × ℝ → ℝ) {z : PParabolic.Space n × ℝ}
    (hz : z ∉ tsupport φ) : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z = 0 := by
  have hfd := fderiv_of_notMem_tsupport ℝ hz
  apply PiLp.ext
  intro i
  simp [PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient, hfd]

/-- The spatial gradient of a test function vanishes outside its topological support. -/
theorem testSpatialGradient_eq_zero_of_notMem_tsupport {n : ℕ}
    (φ : PParabolic.Space n × ℝ → ℝ) {z : PParabolic.Space n × ℝ}
    (hz : z ∉ tsupport φ) : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z = 0 := by
  exact testSpatialGradient_eq_zero_of_notMem_tsupport_private φ hz

private theorem testValue_eq_zero_of_notMem_tsupport {n : ℕ}
    (φ : PParabolic.Space n × ℝ → ℝ) {z : PParabolic.Space n × ℝ}
    (hz : z ∉ tsupport φ) : φ z = 0 := by
  by_contra hne
  have hs : z ∈ Function.support φ := Function.mem_support.mpr hne
  have hsub : Function.support φ ⊆ tsupport φ := subset_tsupport φ
  exact hz (hsub hs)

/-- On an interior compact localization, the source cutoff identity and local
monotonicity produce one measurable limit gradient, strong local convergence
of the original gradients to it, and the shifted weak equation for the limit.
The outer open set is where the source equations hold; the compact collar is
fixed before the test-dependent mollification parameter. -/
private theorem local_shifted_equation_limit_on_interior_compact {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {V C C' : Set (PParabolic.Space n × ℝ)} (hV : IsOpen V)
    (hC : IsCompact C) (hC' : IsCompact C') (hCC' : C ⊆ C') (hC'V : C' ⊆ V)
    {h0 : ℝ} (hh0 : 0 < h0)
    (hbuffer : ∀ z ∈ C, ∀ t : ℝ, |t| ≤ h0 → (z.1,z.2-t) ∈ C')
    {κ : ℝ → ℝ} (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hcκ : HasCompactSupport κ)
    (hκs : tsupport κ ⊆ Set.Icc (-1) 1) (hκn : ∀ t, 0 ≤ κ t) (hκi : ∫ t, κ t = 1)
    (a : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (r : PParabolic.Space n × ℝ → ℝ)
    (vk : ℕ → PParabolic.Space n × ℝ → ℝ) (gk : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (v : PParabolic.Space n × ℝ → ℝ) (N : ℕ)
    (henergy : ∀ k, PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p V (vk k) (gk k))
    (ha : MemLp a p.q (volume.restrict C'))
    (hv : MemLp v p.q (volume.restrict C)) (hv₂ : MemLp v 2 (volume.restrict C))
    (hvk₂ : ∀ k, MemLp (vk k) 2 (volume.restrict C))
    (hvk₂C' : ∀ k, MemLp (vk k) 2 (volume.restrict C'))
    (hg : ∀ k, MemLp (gk k) p.q (volume.restrict C))
    (B : ℝ) (hB : 0 ≤ B)
    (hgbound : ∀ k, ‖(hg k).toLp (gk k)‖ ≤ B)
    (hvlp : Tendsto (fun k => eLpNorm (fun z => vk k z-v z) p.q
      (volume.restrict C)) atTop (𝓝 0))
    (hvl₂ : Tendsto (fun k => eLpNorm (fun z => vk k z-v z) 2
      (volume.restrict C)) atTop (𝓝 0))
    (hweak : ∀ k, N ≤ k → ∀ ψ : PParabolic.Analysis.smoothTestSubmodule V,
      Integrable (fun z => -vk k z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z +
        inner ℝ (PParabolic.Equation.pFlux p (a z + gk k z) - PParabolic.Equation.pFlux p (a z))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z)) (volume.restrict V) ∧
      Integrable (fun z => r z * ψ.val z) (volume.restrict V) ∧
      (∫ z in V, -vk k z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z +
        inner ℝ (PParabolic.Equation.pFlux p (a z + gk k z) - PParabolic.Equation.pFlux p (a z))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z)) = (∫ z in V, r z * ψ.val z)) :
    ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      AEStronglyMeasurable H (volume.restrict (interior C)) ∧
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ interior C →
        MemLp H p.q (volume.restrict K) ∧
        Tendsto (fun k => eLpNorm (fun z => gk k z-H z) p.q (volume.restrict K))
          atTop (𝓝 0)) ∧
      PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (interior C) v H ∧
      (∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ k l,
        MemLp (fun z => PParabolic.Equation.pFlux p (a z + gk k z) - PParabolic.Equation.pFlux p (a z + gk l z))
          p.dual.q (volume.restrict C) ∧
        (eLpNorm (fun z => PParabolic.Equation.pFlux p (a z + gk k z) - PParabolic.Equation.pFlux p (a z + gk l z))
          p.dual.q (volume.restrict C)).toReal ≤ C₀) ∧
      (∀ η : PParabolic.Analysis.smoothTestSubmodule (interior C),
        Tendsto (fun kl : ℕ × ℕ =>
          (∫ z, η.val z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val z *
            (vk kl.1 z-vk kl.2 z)^2 ∂(volume.restrict C)) -
          2 * ∫ z, η.val z * (vk kl.1 z-vk kl.2 z) *
            inner ℝ (PParabolic.Equation.pFlux p (a z + gk kl.1 z)-PParabolic.Equation.pFlux p (a z + gk kl.2 z))
              (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val z) ∂(volume.restrict C))
          (atTop ×ˢ atTop) (𝓝 0)) ∧
      (∀ k l, MemLp (fun z => ‖a z + gk k z‖ + ‖a z + gk l z‖)
        p.q (volume.restrict C)) ∧
      (∃ M : ℝ, ∀ k l,
        (eLpNorm (fun z => ‖a z + gk k z‖ + ‖a z + gk l z‖)
          p.q (volume.restrict C)).toReal ≤ M) ∧
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ interior C →
        Tendsto (fun k => eLpNorm (fun z =>
          (PParabolic.Equation.pFlux p (a z + gk k z)-PParabolic.Equation.pFlux p (a z)) -
            (PParabolic.Equation.pFlux p (a z + H z)-PParabolic.Equation.pFlux p (a z))) p.dual.q (volume.restrict K))
          atTop (𝓝 0)) ∧
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule (interior C),
        (∫ z in interior C, -v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
          inner ℝ (PParabolic.Equation.pFlux p (a z + H z) - PParabolic.Equation.pFlux p (a z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) =
        (∫ z in interior C, r z * φ.val z) := by
  let U₀ := interior C
  have hU₀ : IsOpen U₀ := isOpen_interior
  have hU₀C : U₀ ⊆ C := interior_subset
  have hCV : C ⊆ V := hCC'.trans hC'V
  have henergyC (k : ℕ) : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p C (vk k) (gk k) := by
    refine ⟨(henergy k).1.mono_measure (Measure.restrict_mono hCV le_rfl),
      (henergy k).2.1.mono_measure (Measure.restrict_mono hCV le_rfl), ?_⟩
    intro D hD hDc b T hbT hsub
    exact (henergy k).2.2 D hD hDc b T hbT (hsub.trans hCV)
  have haC : MemLp a p.q (volume.restrict C) :=
    ha.mono_measure (Measure.restrict_mono hCC' le_rfl)
  have hidentity : ∀ η : PParabolic.Analysis.smoothTestSubmodule U₀,
      ∀ᶠ kl : ℕ × ℕ in atTop ×ˢ atTop,
        (∫ z, η.val z ^ 2 * inner ℝ
          (PParabolic.Equation.pFlux p (a z + gk kl.1 z) - PParabolic.Equation.pFlux p (a z + gk kl.2 z))
          (gk kl.1 z - gk kl.2 z) ∂(volume.restrict C)) =
        (∫ z, η.val z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val z *
          (vk kl.1 z-vk kl.2 z)^2 ∂(volume.restrict C)) -
        2 * (∫ z, η.val z * (vk kl.1 z-vk kl.2 z) *
          inner ℝ (PParabolic.Equation.pFlux p (a z + gk kl.1 z) - PParabolic.Equation.pFlux p (a z + gk kl.2 z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val z) ∂(volume.restrict C)) := by
    intro η
    have hid := source_cutoff_identity_for_eventual_equations hn p hV hC hC'
      hCC' hC'V hh0 hbuffer hκ hcκ hκs hκn hκi a r vk gk N henergy ha
      hvk₂C' hweak η
    have hfirst : ∀ᶠ kl : ℕ × ℕ in atTop ×ˢ atTop, N ≤ kl.1 :=
      Filter.tendsto_fst.eventually (Filter.eventually_atTop.2 ⟨N, fun _ h => h⟩)
    have hsecond : ∀ᶠ kl : ℕ × ℕ in atTop ×ˢ atTop, N ≤ kl.2 :=
      Filter.tendsto_snd.eventually (Filter.eventually_atTop.2 ⟨N, fun _ h => h⟩)
    filter_upwards [hfirst, hsecond] with kl hk₁ hk₂
    exact hid kl.1 kl.2 hk₁ hk₂
  have hvkC (k : ℕ) : MemLp (vk k) p.q (volume.restrict C) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen.memLp_compact hV
      (henergy k) hC hCV).1
  have hgC (k : ℕ) : MemLp (gk k) p.q (volume.restrict C) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen.memLp_compact hV
      (henergy k) hC hCV).2
  have hlocal := PParabolic.Regularity.Internal.Resolutivity.Argument.local_gradient_cauchy_of_cutoff_identity hn p
    (Q := C) (U := U₀) hU₀ hU₀C a v vk gk haC hv hv₂
    hvkC hvk₂ hgC B hgbound hvlp hvl₂ (fun k => henergyC k) hidentity
  have hbound : ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ U₀ →
      ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ j, MemLp (gk j) p.q (volume.restrict K) ∧
        eLpNorm (gk j) p.q (volume.restrict K) ≤ ENNReal.ofReal C₀ := by
    intro K hK hKU
    refine ⟨B, hB, fun j => ?_⟩
    have hKC : K ⊆ C := hKU.trans hU₀C
    let μle : volume.restrict K ≤ volume.restrict C := Measure.restrict_mono hKC le_rfl
    refine ⟨(hg j).mono_measure μle, ?_⟩
    have hreal : (eLpNorm (gk j) p.q (volume.restrict C)).toReal ≤ B := by
      simpa only [Lp.norm_toLp] using hgbound j
    have hfinite := (hg j).eLpNorm_ne_top
    calc
      eLpNorm (gk j) p.q (volume.restrict K) ≤ eLpNorm (gk j) p.q (volume.restrict C) :=
        eLpNorm_mono_measure _ μle
      _ = ENNReal.ofReal (eLpNorm (gk j) p.q (volume.restrict C)).toReal :=
        (ENNReal.ofReal_toReal hfinite).symm
      _ ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal hreal
  have hCauchy : ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ U₀ →
      Tendsto (fun ij : ℕ × ℕ =>
        (eLpNorm (fun z => gk ij.1 z-gk ij.2 z) p.q (volume.restrict K)).toReal)
        (atTop ×ˢ atTop) (𝓝 0) := hlocal.1
  obtain ⟨H, hHm, hglobal⟩ :=
    exists_global_strong_localLp_limit_of_cauchy p U₀ hU₀ gk hbound hCauchy
  have hRaw : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U₀ v H := by
    have hvAEM : AEStronglyMeasurable v (volume.restrict U₀) :=
      hv.1.mono_measure (Measure.restrict_mono hU₀C le_rfl)
    refine ⟨hvAEM, hHm, ?_⟩
    intro D hD hDc b T hbT hsubset
    let K := closure (PParabolic.spaceTimeCylinder D b T)
    have hK_eq : closure (PParabolic.spaceTimeCylinder D b T) = closure D ×ˢ Set.Icc b T := by
      rw [PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo hbT.ne]
    have hK : IsCompact K := by
      dsimp [K]
      rw [hK_eq]
      exact hDc.prod isCompact_Icc
    have hKU : K ⊆ U₀ := by
      dsimp [K]
      rw [hK_eq]
      exact hsubset
    have hKC : K ⊆ C := hKU.trans hU₀C
    have hmu : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T ≤ volume.restrict K := by
      rw [show PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T = volume.restrict (PParabolic.spaceTimeCylinder D b T) by
        rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]; rfl]
      exact Measure.restrict_mono subset_closure le_rfl
    have hmuC : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T ≤ volume.restrict C :=
      hmu.trans (Measure.restrict_mono hKC le_rfl)
    have hvCyl : MemLp v p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) :=
      hv.mono_measure hmuC
    have hHCyl : MemLp H p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) :=
      (hglobal K hK hKU).1.mono_measure hmu
    have henergySeq : ∀ j, PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T (vk j) (gk j) :=
      fun j => (henergyC j).2.2 D hD hDc b T hbT (hsubset.trans hU₀C)
    have hvkCyl (j : ℕ) : MemLp (vk j) p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) :=
      (henergySeq j).value_memLp
    have hvlimCyl : Tendsto (fun j => eLpNorm (fun z => vk j z-v z) p.q
        (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hvlp
        (fun _ => zero_le)
      intro j
      exact eLpNorm_mono_measure _ hmuC
    have hHstrongCyl : Tendsto (fun j => eLpNorm (fun z => gk j z-H z) p.q
        (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (hglobal K hK hKU).2 (fun _ => zero_le)
      intro j
      exact eLpNorm_mono_measure _ hmu
    exact limit_gradient_is_distributional_on_cylinder p D
      (hDc.isBounded.subset subset_closure) b T hbT vk gk v H henergySeq
      hvCyl hHCyl hvlimCyl hHstrongCyl
  have ηzero : PParabolic.Analysis.smoothTestSubmodule U₀ := 0
  have hfluxSource := PParabolic.Regularity.Internal.Resolutivity.Argument.local_flux_bound_and_cutoff_rhs hn p hU₀ hU₀C a v vk gk
    haC hv hv₂ hvkC hvk₂ hgC B hgbound hvlp hvl₂ (fun k => henergyC k) ηzero
  refine ⟨H, hHm, (hglobal), hRaw, hfluxSource.1, ?_, hlocal.2.1,
    hlocal.2.2, ?_, ?_⟩
  · intro η
    exact (PParabolic.Regularity.Internal.Resolutivity.Argument.local_flux_bound_and_cutoff_rhs hn p hU₀ hU₀C a v vk gk
      haC hv hv₂ hvkC hvk₂ hgC B hgbound hvlp hvl₂ (fun k => henergyC k) η).2.2.2
  · intro K hK hKU
    let μ := volume.restrict K
    let μC := volume.restrict C
    let μleC : μ ≤ μC := Measure.restrict_mono (hKU.trans hU₀C) le_rfl
    have hAloc : MemLp a p.q μ := haC.mono_measure μleC
    have hGloc (j : ℕ) : MemLp (gk j) p.q μ :=
      hgC j |>.mono_measure μleC
    have hHloc : MemLp H p.q μ := (hglobal K hK hKU).1
    have hgradloc := (hglobal K hK hKU).2
    have hshift := shifted_flux_tendsto_of_gradient_tendsto hn p a gk H
      hAloc hGloc hHloc hgradloc
    apply hshift.congr'
    filter_upwards [] with j
    apply eLpNorm_congr_ae
    filter_upwards [] with z
    simp [sub_sub_sub_cancel_right]
  · intro φ
    let K := tsupport φ.val
    let μ := volume.restrict K
    have hK : IsCompact K := φ.property.2.1
    have hKU : K ⊆ U₀ := φ.property.2.2
    have hKV : K ⊆ V := hKU.trans (hU₀C.trans hCV)
    have hμfinite : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
    let : IsFiniteMeasure μ := hμfinite
    have μleV : μ ≤ volume.restrict V := Measure.restrict_mono hKV le_rfl
    have μleC : μ ≤ volume.restrict C := Measure.restrict_mono (hKU.trans hU₀C) le_rfl
    have μleC' : μ ≤ volume.restrict C' :=
      Measure.restrict_mono (hKU.trans (hU₀C.trans hCC')) le_rfl
    have hA : MemLp a p.q μ := ha.mono_measure μleC'
    have hVseq (j : ℕ) : MemLp (vk j) p.q μ :=
      (PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen.memLp_compact hV
        (henergy j) hK hKV).1
    have hG (j : ℕ) : MemLp (gk j) p.q μ :=
      (PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen.memLp_compact hV
        (henergy j) hK hKV).2
    have hVm : MemLp v p.q μ := hv.mono_measure μleC
    have hVl : Tendsto (fun j => eLpNorm (fun z => vk j z-v z) p.q μ)
        atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hvlp
      · intro j
        exact zero_le
      · intro j
        exact eLpNorm_mono_measure _ μleC
    have hH : MemLp H p.q μ := (hglobal K hK hKU).1
    have hHstrong : Tendsto (fun j => eLpNorm (fun z => gk j z-H z) p.q μ)
        atTop (𝓝 0) := (hglobal K hK hKU).2
    let Fk : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun j z =>
      PParabolic.Equation.pFlux p (a z+gk j z)-PParabolic.Equation.pFlux p (a z)
    let F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
      PParabolic.Equation.pFlux p (a z+H z)-PParabolic.Equation.pFlux p (a z)
    have hFk (j : ℕ) : MemLp (Fk j) p.dual.q μ := by
      exact (PParabolic.Equation.Internal.memLp_pFlux p (hA.add (hG j))).sub (PParabolic.Equation.Internal.memLp_pFlux p hA)
    have hF : MemLp F p.dual.q μ := by
      exact (PParabolic.Equation.Internal.memLp_pFlux p (hA.add hH)).sub (PParabolic.Equation.Internal.memLp_pFlux p hA)
    have hFl : Tendsto (fun j => eLpNorm (fun z => Fk j z-F z) p.dual.q μ)
        atTop (𝓝 0) := by
      have h := shifted_flux_tendsto_of_gradient_tendsto hn p a gk H hA hG hH hHstrong
      apply h.congr'
      filter_upwards [] with j
      apply eLpNorm_congr_ae
      filter_upwards [] with z
      simp [Fk, F, sub_sub_sub_cancel_right]
    have hψt : MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val)
        (ENNReal.ofReal p.conjugate) μ :=
      (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative φ.property.1 φ.property.2.1
        (ENNReal.ofReal p.conjugate) volume).restrict K
    have hψx : MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val) p.q μ :=
      (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient φ.property.1 φ.property.2.1 p.q volume).restrict K
    have hrψ : Integrable (fun z => r z * φ.val z) μ := by
      let htest : PParabolic.Analysis.smoothTestSubmodule V :=
        ⟨φ.val, φ.property.1, φ.property.2.1,
          φ.property.2.2.trans (hU₀C.trans hCV)⟩
      have h := (hweak N le_rfl htest).2.1.mono_measure μleV
      have hv : (htest : PParabolic.Space n × ℝ → ℝ) = φ.val := by
        funext z
        simp [htest]
      simpa only [hv] using h
    have hpconj : Real.HolderConjugate p.val p.conjugate :=
      Real.HolderConjugate.conjExponent p.one_lt
    let : ENNReal.HolderConjugate p.q (ENNReal.ofReal p.conjugate) := hpconj.ennrealOfReal
    have htime : Integrable (fun z => -v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z) μ :=
      (hVm.neg).integrable_mul hψt
    have hfluxInt : Integrable (fun z => inner ℝ (F z)
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) μ := PParabolic.Analysis.Internal.integrable_dual_inner p hF hψx
    have hlimitIntegrable : Integrable (fun z => -v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
        inner ℝ (F z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) μ := htime.add hfluxInt
    have hzeroL (z : PParabolic.Space n × ℝ) (hz : z ∉ K) :
        -v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
          inner ℝ (F z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z) = 0 := by
      rw [testTimeDerivative_eq_zero_of_notMem_tsupport φ.val hz,
        testSpatialGradient_eq_zero_of_notMem_tsupport φ.val hz]
      simp
    have hzeroR (z : PParabolic.Space n × ℝ) (hz : z ∉ K) : r z * φ.val z = 0 := by
      simp [testValue_eq_zero_of_notMem_tsupport φ.val hz]
    have hsetV {f : PParabolic.Space n × ℝ → ℝ} (hzero : ∀ z, z ∉ K → f z = 0)
        (hf : Integrable f μ) :
        (∫ z in V, f z ∂volume) = ∫ z, f z ∂μ := by
      calc
        (∫ z in V, f z ∂volume) = ∫ z in K, f z ∂volume :=
          integral_compact_support_set_eq hKV f hzero
        _ = ∫ z, f z ∂volume := by
          have hu := integral_compact_support_set_eq (K := K) (U := Set.univ)
            (subset_univ K) f hzero
          calc
            (∫ z in K, f z ∂volume) = ∫ z in Set.univ, f z ∂volume := hu.symm
            _ = ∫ z, f z ∂volume := setIntegral_univ
        _ = ∫ z, f z ∂μ := integral_volume_eq_restrict_of_supported
          hK.measurableSet f hzero hf
    let htestV : PParabolic.Analysis.smoothTestSubmodule V :=
      ⟨φ.val, φ.property.1, φ.property.2.1,
        φ.property.2.2.trans (hU₀C.trans hCV)⟩
    have htestVval : (htestV : PParabolic.Space n × ℝ → ℝ) = φ.val := by
      funext z
      simp [htestV]
    have hweakμ : ∀ᶠ j in atTop,
        Integrable (fun z => -vk j z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
          inner ℝ (Fk j z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) μ ∧
        (∫ z, -vk j z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
          inner ℝ (Fk j z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z) ∂μ) =
        ∫ z, r z * φ.val z ∂μ := by
      filter_upwards [Filter.eventually_atTop.2 ⟨N, fun j hj => hj⟩] with j hj
      have hsource := hweak j hj htestV
      have hleftInt0V : Integrable (fun z => -vk j z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative htestV.val z +
          inner ℝ (PParabolic.Equation.pFlux p (a z + gk j z) - PParabolic.Equation.pFlux p (a z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient htestV.val z)) μ :=
        hsource.1.mono_measure μleV
      have hleftInt0 : Integrable (fun z => -vk j z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
          inner ℝ (PParabolic.Equation.pFlux p (a z + gk j z) - PParabolic.Equation.pFlux p (a z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) μ :=
        by simpa [htestV] using hleftInt0V
      have hleftInt : Integrable (fun z => -vk j z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
          inner ℝ (Fk j z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) μ :=
        by simpa only [Fk] using hleftInt0
      have hrightInt0 : Integrable (fun z => r z * htestV.val z) μ :=
        hsource.2.1.mono_measure μleV
      have hrightInt : Integrable (fun z => r z * φ.val z) μ := by
        simpa [htestV] using hrightInt0
      have hleftZero (z : PParabolic.Space n × ℝ) (hz : z ∉ K) :
          -vk j z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
            inner ℝ (Fk j z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z) = 0 := by
        rw [testTimeDerivative_eq_zero_of_notMem_tsupport φ.val hz,
          testSpatialGradient_eq_zero_of_notMem_tsupport φ.val hz]
        simp
      have heq := hsource.2.2
      have hleft := hsetV hleftZero hleftInt
      have hright := hsetV hzeroR hrightInt
      have heq' : (∫ z in V, -vk j z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
          inner ℝ (Fk j z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z) ∂volume) =
          ∫ z in V, r z * φ.val z ∂volume := by
        simpa [Fk, htestV] using heq
      exact ⟨hleftInt, by rw [← hleft, ← hright]; exact heq'⟩
    have hpsiTinf : MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val) ∞ μ :=
      (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative φ.property.1 φ.property.2.1 ∞ volume).restrict K
    have hpass := pass_eventual_shifted_equation_to_limit p vk v Fk F
      (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val) (fun z => r z*φ.val z)
      hVseq hVm hVl hFk hF hFl
      hpsiTinf
      hψx hrψ hweakμ
    have hsetU : (∫ z in U₀, -v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
        inner ℝ (F z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z) ∂volume) =
      ∫ z, -v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
        inner ℝ (F z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z) ∂μ := by
      calc
        (∫ z in U₀, -v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
            inner ℝ (F z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z) ∂volume) =
          ∫ z in K, -v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
            inner ℝ (F z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z) ∂volume :=
          integral_compact_support_set_eq hKU _ hzeroL
        _ = ∫ z, -v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
            inner ℝ (F z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z) ∂volume := by
          have hu := integral_compact_support_set_eq (K := K) (U := Set.univ)
            (subset_univ K) _ hzeroL
          calc
            (∫ z in K, -v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
                inner ℝ (F z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z) ∂volume) =
              ∫ z in Set.univ, -v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
                inner ℝ (F z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z) ∂volume := hu.symm
            _ = ∫ z, -v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
                inner ℝ (F z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z) ∂volume := setIntegral_univ
        _ = ∫ z, -v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
            inner ℝ (F z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z) ∂μ :=
          integral_volume_eq_restrict_of_supported hK.measurableSet _ hzeroL hlimitIntegrable
    have hrsetU : (∫ z in U₀, r z*φ.val z ∂volume) =
        ∫ z, r z*φ.val z ∂μ := by
      calc
        (∫ z in U₀, r z*φ.val z ∂volume) = ∫ z in K, r z*φ.val z ∂volume :=
          integral_compact_support_set_eq hKU _ hzeroR
        _ = ∫ z, r z*φ.val z ∂volume := by
          have hu := integral_compact_support_set_eq (K := K) (U := Set.univ)
            (subset_univ K) _ hzeroR
          calc
            (∫ z in K, r z*φ.val z ∂volume) = ∫ z in Set.univ, r z*φ.val z ∂volume := hu.symm
            _ = ∫ z, r z*φ.val z ∂volume := setIntegral_univ
        _ = ∫ z, r z*φ.val z ∂μ :=
          integral_volume_eq_restrict_of_supported hK.measurableSet _ hzeroR hrψ
    simpa only [Fk, F] using (hsetU.trans (hpass.2.trans hrsetU.symm))

end Wiener.Resolutivity.Argument
end


@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open Topology
open scoped ENNReal ContDiff Topology
open Wiener.LocalEnergy.Weak

namespace Wiener.Resolutivity.Argument

private theorem support_open_of_continuous {E : Type*} [TopologicalSpace E]
    {f : E → ℝ} (hf : Continuous f) : IsOpen (Function.support f) := by
  change IsOpen {x | f x ≠ 0}
  exact (isOpen_ne : IsOpen {x : ℝ | x ≠ 0}).preimage hf

private theorem exists_time_shift_buffer_of_compact_subset_open {n : ℕ}
    {C O : Set (PParabolic.Space n × ℝ)} (hC : IsCompact C) (hO : IsOpen O)
    (hCO : C ⊆ O) :
    ∃ h0 : ℝ, 0 < h0 ∧ ∀ z ∈ C, ∀ t : ℝ, |t| ≤ h0 → (z.1,z.2-t) ∈ O := by
  classical
  let shift : ((PParabolic.Space n × ℝ) × ℝ) → PParabolic.Space n × ℝ :=
    fun q => (q.1.1, q.1.2 - q.2)
  have hshift : Continuous shift := by fun_prop
  let W : Set ((PParabolic.Space n × ℝ) × ℝ) := shift ⁻¹' O
  have hW : IsOpen W := hO.preimage hshift
  have hlocal (z : PParabolic.Space n × ℝ) (hz : z ∈ C) :
      ∃ q : ℝ × ℝ, 0 < q.1 ∧ 0 < q.2 ∧
        Metric.ball z q.1 ×ˢ Metric.ball 0 q.2 ⊆ W := by
    have hpoint : (z,0) ∈ W := by
      change (z.1,z.2-0) ∈ O
      simpa using hCO hz
    have hmem : W ∈ 𝓝 (z,0) := (isOpen_iff_mem_nhds.mp hW) (z,0) hpoint
    obtain ⟨A,hA,B,hB,hAB⟩ := mem_nhds_prod_iff.mp hmem
    obtain ⟨r,hr,hAr⟩ := Metric.mem_nhds_iff.mp hA
    obtain ⟨δ,hδ,hBδ⟩ := Metric.mem_nhds_iff.mp hB
    refine ⟨(r,δ),hr,hδ,?_⟩
    intro q hq
    exact hAB ⟨hAr hq.1,hBδ hq.2⟩
  let data : ∀ z : PParabolic.Space n × ℝ, z ∈ C → ℝ × ℝ :=
    fun z hz => Classical.choose (hlocal z hz)
  have data_spec (z : PParabolic.Space n × ℝ) (hz : z ∈ C) :
      0 < (data z hz).1 ∧ 0 < (data z hz).2 ∧
        Metric.ball z (data z hz).1 ×ˢ Metric.ball 0 (data z hz).2 ⊆ W :=
    Classical.choose_spec (hlocal z hz)
  let radius (z : PParabolic.Space n × ℝ) : ℝ :=
    if hz : z ∈ C then (data z hz).1 else 1
  let timeRadius (z : PParabolic.Space n × ℝ) : ℝ :=
    if hz : z ∈ C then (data z hz).2 else 1
  let cover (z : PParabolic.Space n × ℝ) : Set (PParabolic.Space n × ℝ) :=
    if hz : z ∈ C then Metric.ball z (radius z / 2) else ∅
  have hcoverOpen (z : PParabolic.Space n × ℝ) : IsOpen (cover z) := by
    by_cases hz : z ∈ C
    · simp [cover,hz]
    · simp [cover,hz]
  have hcover : C ⊆ ⋃ z, cover z := by
    intro z hz
    apply mem_iUnion.2
    refine ⟨z,?_⟩
    have hr : 0 < radius z := by simpa [radius,hz] using (data_spec z hz).1
    rw [show cover z = Metric.ball z (radius z/2) by simp [cover,hz]]
    exact Metric.mem_ball.mpr (by rw [dist_self]; linarith)
  by_cases hCempty : C = ∅
  · refine ⟨1,by norm_num,?_⟩
    intro z hz t htz
    simp [hCempty] at hz
  · obtain ⟨s,hs⟩ := hC.elim_finite_subcover cover hcoverOpen hcover
    have hCne : C.Nonempty := Set.nonempty_iff_ne_empty.mpr hCempty
    have hsNonempty : s.Nonempty := by
      obtain ⟨z,hz⟩ := hCne
      have hzcover : z ∈ ⋃ i ∈ s, cover i := hs hz
      simp only [mem_iUnion] at hzcover
      obtain ⟨i,hi,_⟩ := hzcover
      exact ⟨i,hi⟩
    let h0 : ℝ := s.inf' hsNonempty (fun z => timeRadius z / 2)
    have htimePos (z : PParabolic.Space n × ℝ) : 0 < timeRadius z := by
      by_cases hz : z ∈ C
      · simpa [timeRadius,hz] using (data_spec z hz).2.1
      · simp [timeRadius,hz]
    have h0pos : 0 < h0 := by
      change 0 < s.inf' hsNonempty (fun z => timeRadius z / 2)
      rw [Finset.lt_inf'_iff hsNonempty]
      intro z hz
      exact half_pos (htimePos z)
    refine ⟨h0,h0pos,?_⟩
    intro z hz t htz
    have hzcover : z ∈ ⋃ i ∈ s, cover i := hs hz
    simp only [mem_iUnion] at hzcover
    obtain ⟨i,hi,hzi⟩ := hzcover
    have hiC : i ∈ C := by
      by_cases hiC : i ∈ C
      · exact hiC
      · simp [cover,hiC] at hzi
    have hrpos : 0 < radius i := by simpa [radius,hiC] using (data_spec i hiC).1
    have hδpos : 0 < timeRadius i := htimePos i
    have h0le : h0 ≤ timeRadius i/2 := by
      dsimp [h0]
      exact Finset.inf'_le _ hi
    have hzsmall : dist z i < radius i/2 := Metric.mem_ball.mp (by simpa [cover,hiC] using hzi)
    have hzlarge : z ∈ Metric.ball i (radius i) :=
      Metric.mem_ball.mpr (lt_of_lt_of_le hzsmall (by linarith))
    have htball : t ∈ Metric.ball 0 (timeRadius i) := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      calc
        |t| ≤ h0 := htz
        _ ≤ timeRadius i/2 := h0le
        _ < timeRadius i := half_lt_self hδpos
    have hpair : (z,t) ∈ Metric.ball i (data i hiC).1 ×ˢ
        Metric.ball 0 (data i hiC).2 := by
      refine ⟨?_,?_⟩
      · have : radius i = (data i hiC).1 := by simp [radius,hiC]
        simpa [this] using hzlarge
      · have : timeRadius i = (data i hiC).2 := by simp [timeRadius,hiC]
        simpa [this] using htball
    have hWmem : (z,t) ∈ W := (data_spec i hiC).2.2 hpair
    exact hWmem

private theorem exists_three_compact_collars {n : ℕ} {K U : Set (PParabolic.Space n × ℝ)}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ C C' V C'' : Set (PParabolic.Space n × ℝ), IsCompact C ∧ IsCompact C' ∧
      IsOpen V ∧ IsCompact C'' ∧ K ⊆ interior C ∧ C ⊆ C' ∧ C' ⊆ V ∧
      V ⊆ C'' ∧ C'' ⊆ U ∧ ∃ h0 : ℝ, 0 < h0 ∧
        ∀ z ∈ C, ∀ t : ℝ, |t| ≤ h0 → (z.1,z.2-t) ∈ C' := by
  obtain ⟨χ₀,hχ₀,hcχ₀,hsχ₀,h₀₁,h₀near⟩ :=
    PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hK hU hKU
  let C := tsupport χ₀
  have hCcompact : IsCompact C := hcχ₀.isCompact
  have hCsub : C ⊆ U := hsχ₀
  have hSuppOpen₀ : IsOpen (Function.support χ₀) := support_open_of_continuous hχ₀.continuous
  have hKsupport : K ⊆ Function.support χ₀ := by
    intro z hz
    have hfilter : 𝓝 z ≤ 𝓝ˢ K := by
      rw [← nhdsSet_singleton]
      exact nhdsSet_mono (Set.singleton_subset_iff.mpr hz)
    have hevent : ∀ᶠ x in 𝓝 z, χ₀ x = 1 := h₀near.filter_mono hfilter
    have hx : χ₀ z = 1 := Filter.Eventually.self_of_nhds (x := z)
      (p := fun x => χ₀ x = 1) hevent
    exact Function.mem_support.mpr (by rw [hx]; norm_num)
  have hKinterior : K ⊆ interior C :=
    hKsupport.trans (interior_maximal (subset_tsupport χ₀) hSuppOpen₀)
  obtain ⟨χ₁,hχ₁,hcχ₁,hsχ₁,h₁₁,h₁near⟩ :=
    PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hCcompact hU hCsub
  let C' := tsupport χ₁
  have hC'compact : IsCompact C' := hcχ₁.isCompact
  have hCtoSupport₁ : C ⊆ Function.support χ₁ := by
    intro z hz
    have hfilter : 𝓝 z ≤ 𝓝ˢ C := by
      rw [← nhdsSet_singleton]
      exact nhdsSet_mono (Set.singleton_subset_iff.mpr hz)
    have hevent : ∀ᶠ x in 𝓝 z, χ₁ x = 1 := h₁near.filter_mono hfilter
    have hx : χ₁ z = 1 := Filter.Eventually.self_of_nhds (x := z)
      (p := fun x => χ₁ x = 1) hevent
    exact Function.mem_support.mpr (by rw [hx]; norm_num)
  have hCC' : C ⊆ C' := hCtoSupport₁.trans (subset_tsupport χ₁)
  have hCopenC' : C ⊆ Function.support χ₁ := hCtoSupport₁
  have hSuppOpen₁ : IsOpen (Function.support χ₁) := support_open_of_continuous hχ₁.continuous
  obtain ⟨h0,hh0,hbuffer0⟩ :=
    exists_time_shift_buffer_of_compact_subset_open hCcompact hSuppOpen₁ hCopenC'
  have hbuffer : ∀ z ∈ C, ∀ t : ℝ, |t| ≤ h0 → (z.1,z.2-t) ∈ C' := by
    intro z hz t ht
    exact (subset_tsupport χ₁) (hbuffer0 z hz t ht)
  obtain ⟨χ₂,hχ₂,hcχ₂,hsχ₂,h₂₁,h₂near⟩ :=
    PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hC'compact hU hsχ₁
  let V := Function.support χ₂
  have hVopen : IsOpen V := support_open_of_continuous hχ₂.continuous
  have hC'V : C' ⊆ V := by
    intro z hz
    have hfilter : 𝓝 z ≤ 𝓝ˢ C' := by
      rw [← nhdsSet_singleton]
      exact nhdsSet_mono (Set.singleton_subset_iff.mpr hz)
    have hevent : ∀ᶠ x in 𝓝 z, χ₂ x = 1 := h₂near.filter_mono hfilter
    have hx : χ₂ z = 1 := Filter.Eventually.self_of_nhds (x := z)
      (p := fun x => χ₂ x = 1) hevent
    exact Function.mem_support.mpr (by rw [hx]; norm_num)
  let C'' := tsupport χ₂
  have hC''compact : IsCompact C'' := hcχ₂.isCompact
  have hVC'' : V ⊆ C'' := subset_tsupport χ₂
  have hC''U : C'' ⊆ U := hsχ₂
  exact ⟨C,C',V,C'',hCcompact,hC'compact,hVopen,hC''compact,
    hKinterior,hCC',hC'V,hVC'',hC''U,h0,hh0,hbuffer⟩

private theorem exists_source_time_mollifier :
    ∃ κ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) κ ∧ HasCompactSupport κ ∧
      tsupport κ ⊆ Set.Icc (-1) 1 ∧ (∀ t, 0 ≤ κ t) ∧ ∫ t, κ t = 1 := by
  let K : Set ℝ := Set.Icc (-1/2) (1/2)
  let O : Set ℝ := Set.Ioo (-1) 1
  have hK : IsCompact K := isCompact_Icc
  have hKO : K ⊆ O := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨χ,hχ,hχc,hχsupport,hχ01,hχnear⟩ :=
    PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hK isOpen_Ioo hKO
  have hχ0 : χ 0 = 1 := by
    have hfilter : 𝓝 (0:ℝ) ≤ 𝓝ˢ K := by
      rw [← nhdsSet_singleton]
      exact nhdsSet_mono (Set.singleton_subset_iff.mpr (by norm_num [K]))
    have hevent : ∀ᶠ x in 𝓝 (0:ℝ), χ x = 1 := hχnear.filter_mono hfilter
    exact Filter.Eventually.self_of_nhds (x := (0:ℝ)) (p := fun x => χ x = 1) hevent
  have hχnonneg : ∀ t, 0 ≤ χ t := fun t => (hχ01 t).1
  have hIpos : 0 < ∫ t, χ t :=
    hχ.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hχc hχnonneg
      (by rw [hχ0]; norm_num)
  let I : ℝ := ∫ t, χ t
  let κ : ℝ → ℝ := fun t => χ t / I
  have hκsmooth : ContDiff ℝ (⊤ : ℕ∞) κ := hχ.div_const I
  have hκsupportFn : Function.support κ ⊆ Function.support χ := by
    intro t ht
    change κ t ≠ 0 at ht
    change χ t ≠ 0
    intro hzero
    apply ht
    simp [κ,hzero]
  have hκtsupport : tsupport κ ⊆ tsupport χ := closure_mono hκsupportFn
  have hκcompact : HasCompactSupport κ := by
    apply HasCompactSupport.of_support_subset_isCompact hχc.isCompact
    intro t ht
    exact hκtsupport (subset_tsupport κ ht)
  have hκrange : ∀ t, 0 ≤ κ t := fun t => div_nonneg (hχnonneg t) (le_of_lt hIpos)
  have hκs : tsupport κ ⊆ Set.Icc (-1) 1 := hκtsupport.trans
    (hχsupport.trans Set.Ioo_subset_Icc_self)
  have hκi : ∫ t, κ t = 1 := by
    dsimp [κ,I]
    rw [show (fun t : ℝ => χ t / (∫ t, χ t)) = fun t => (∫ t, χ t)⁻¹ * χ t by
      funext t
      ring]
    rw [integral_const_mul]
    field_simp
  exact ⟨κ,hκsmooth,hκcompact,hκs,hκrange,hκi⟩

end Wiener.Resolutivity.Argument
end


@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open Topology
open scoped ENNReal ContDiff Topology
open Wiener.LocalEnergy.Weak

namespace Wiener.Resolutivity.Argument

private theorem local_gradient_cauchy_from_local_source_equations {n : ℕ}
    (hn : 1 ≤ n) (p : PParabolic.Exponent) {Q U : Set (PParabolic.Space n × ℝ)}
    (hU : IsOpen U) (hUQ : U ⊆ Q)
    (a : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (r : PParabolic.Space n × ℝ → ℝ)
    (vk : ℕ → PParabolic.Space n × ℝ → ℝ) (gk : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (v : PParabolic.Space n × ℝ → ℝ)
    (henergy : ∀ k, PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Q (vk k) (gk k))
    (ha : MemLp a p.q (volume.restrict Q))
    (hv : MemLp v p.q (volume.restrict Q))
    (hv₂ : MemLp v 2 (volume.restrict Q))
    (hvk : ∀ k, MemLp (vk k) p.q (volume.restrict Q))
    (hvk₂ : ∀ k, MemLp (vk k) 2 (volume.restrict Q))
    (hg : ∀ k, MemLp (gk k) p.q (volume.restrict Q))
    (B : ℝ) (_hB : 0 ≤ B)
    (hgbound : ∀ k, ‖(hg k).toLp (gk k)‖ ≤ B)
    (hvlp : Tendsto (fun k => eLpNorm (fun z => vk k z-v z) p.q
      (volume.restrict Q)) atTop (𝓝 0))
    (hvl₂ : Tendsto (fun k => eLpNorm (fun z => vk k z-v z) 2
      (volume.restrict Q)) atTop (𝓝 0))
    (hweakLocal : ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ U →
      ∃ N : ℕ, ∀ k, N ≤ k → ∀ ψ : PParabolic.Analysis.smoothTestSubmodule U,
        tsupport ψ.val ⊆ K →
        Integrable (fun z => -vk k z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z +
          inner ℝ (PParabolic.Equation.pFlux p (a z + gk k z) - PParabolic.Equation.pFlux p (a z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z)) (volume.restrict U) ∧
        Integrable (fun z => r z * ψ.val z) (volume.restrict U) ∧
        (∫ z in U, -vk k z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z +
          inner ℝ (PParabolic.Equation.pFlux p (a z + gk k z) - PParabolic.Equation.pFlux p (a z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z)) =
        (∫ z in U, r z * ψ.val z)) :
    ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ U →
      Tendsto (fun kl : ℕ × ℕ =>
        (eLpNorm (fun z => gk kl.1 z-gk kl.2 z) p.q
          (volume.restrict K)).toReal) (atTop ×ˢ atTop) (𝓝 0) ∧
      (∀ k l, MemLp (fun z => ‖a z + gk k z‖ + ‖a z + gk l z‖)
        p.q (volume.restrict K)) ∧
      ∃ M : ℝ, ∀ k l,
        (eLpNorm (fun z => ‖a z + gk k z‖ + ‖a z + gk l z‖)
          p.q (volume.restrict K)).toReal ≤ M := by
  obtain ⟨κ,hκ,hκc,hκs,hκn,hκi⟩ := exists_source_time_mollifier
  intro K hK hKU
  obtain ⟨C,C',V,C'',hC,hC',hV,hC'',hKinterior,hCC',hC'V,hVC'',hC''U,h0,hh0,hbuffer⟩ :=
    exists_three_compact_collars hK hU hKU
  have hVQ : V ⊆ Q := hVC''.trans (hC''U.trans hUQ)
  have hC'Q : C' ⊆ Q := hC'V.trans (hVC''.trans (hC''U.trans hUQ))
  have hCQ : C ⊆ Q := hCC'.trans hC'Q
  obtain ⟨N,hweakC''⟩ := hweakLocal C'' hC'' hC''U
  have henergyV (k : ℕ) : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p V (vk k) (gk k) := by
    refine ⟨(henergy k).1.mono_measure (Measure.restrict_mono hVQ le_rfl),
      (henergy k).2.1.mono_measure (Measure.restrict_mono hVQ le_rfl),?_⟩
    intro D hD hDc b T hbT hsub
    exact (henergy k).2.2 D hD hDc b T hbT (hsub.trans hVQ)
  have haC' : MemLp a p.q (volume.restrict C') :=
    ha.mono_measure (Measure.restrict_mono hC'Q le_rfl)
  have hvk₂C' (k : ℕ) : MemLp (vk k) 2 (volume.restrict C') :=
    (hvk₂ k).mono_measure (Measure.restrict_mono hC'Q le_rfl)
  have hweakV : ∀ k, N ≤ k → ∀ ψ : PParabolic.Analysis.smoothTestSubmodule V,
      Integrable (fun z => -vk k z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z +
        inner ℝ (PParabolic.Equation.pFlux p (a z + gk k z) - PParabolic.Equation.pFlux p (a z))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z)) (volume.restrict V) ∧
      Integrable (fun z => r z * ψ.val z) (volume.restrict V) ∧
      (∫ z in V, -vk k z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z +
        inner ℝ (PParabolic.Equation.pFlux p (a z + gk k z) - PParabolic.Equation.pFlux p (a z))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z)) = (∫ z in V, r z * ψ.val z) := by
    intro k hk ψ
    have hVU' : V ⊆ U := hVC''.trans hC''U
    let ψU : PParabolic.Analysis.smoothTestSubmodule U :=
      ⟨ψ.val,ψ.property.1,ψ.property.2.1,ψ.property.2.2.trans hVU'⟩
    have hsuppC'' : tsupport ψU.val ⊆ C'' := ψ.property.2.2.trans hVC''
    obtain ⟨hleftU,hrightU,heqU⟩ := hweakC'' k hk ψU hsuppC''
    have hleftV : Integrable
        (fun z => -vk k z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z +
          inner ℝ (PParabolic.Equation.pFlux p (a z + gk k z) - PParabolic.Equation.pFlux p (a z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z)) (volume.restrict V) :=
      hleftU.mono_measure (Measure.restrict_mono hVU' le_rfl)
    have hrightV : Integrable (fun z => r z * ψ.val z) (volume.restrict V) :=
      hrightU.mono_measure (Measure.restrict_mono hVU' le_rfl)
    have hleftzero (z : PParabolic.Space n × ℝ) (hz : z ∉ tsupport ψ.val) :
        -vk k z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z +
          inner ℝ (PParabolic.Equation.pFlux p (a z + gk k z) - PParabolic.Equation.pFlux p (a z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z) = 0 := by
      rw [testTimeDerivative_eq_zero_of_notMem_tsupport ψ.val hz,
        testSpatialGradient_eq_zero_of_notMem_tsupport ψ.val hz]
      simp
    have hrightzero (z : PParabolic.Space n × ℝ) (hz : z ∉ tsupport ψ.val) :
        r z * ψ.val z = 0 := by
      simp [testValue_eq_zero_of_notMem_tsupport ψ.val hz]
    have heqU' :
        (∫ z in U, -vk k z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z +
          inner ℝ (PParabolic.Equation.pFlux p (a z + gk k z) - PParabolic.Equation.pFlux p (a z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z)) =
        (∫ z in U, r z * ψ.val z) := by
      simpa [ψU] using heqU
    have heqV :
        (∫ z in V, -vk k z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z +
          inner ℝ (PParabolic.Equation.pFlux p (a z + gk k z) - PParabolic.Equation.pFlux p (a z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z)) =
        (∫ z in V, r z * ψ.val z) := by
      calc
        _ = ∫ z in tsupport ψ.val,
            -vk k z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z +
              inner ℝ (PParabolic.Equation.pFlux p (a z + gk k z) - PParabolic.Equation.pFlux p (a z))
                (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z) :=
          integral_compact_support_set_eq ψ.property.2.2 _ hleftzero
        _ = ∫ z in U,
            -vk k z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z +
              inner ℝ (PParabolic.Equation.pFlux p (a z + gk k z) - PParabolic.Equation.pFlux p (a z))
                (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z) :=
          (integral_compact_support_set_eq ψU.property.2.2 _ hleftzero).symm
        _ = ∫ z in U, r z * ψ.val z := heqU'
        _ = ∫ z in tsupport ψ.val, r z * ψ.val z :=
          integral_compact_support_set_eq ψU.property.2.2 _ hrightzero
        _ = ∫ z in V, r z * ψ.val z :=
          (integral_compact_support_set_eq ψ.property.2.2 _ hrightzero).symm
    exact ⟨hleftV,hrightV,heqV⟩
  have hidentity : ∀ η : PParabolic.Analysis.smoothTestSubmodule (interior C),
      ∀ᶠ kl : ℕ × ℕ in atTop ×ˢ atTop,
        (∫ z, η.val z ^ 2 * inner ℝ
          (PParabolic.Equation.pFlux p (a z + gk kl.1 z) - PParabolic.Equation.pFlux p (a z + gk kl.2 z))
          (gk kl.1 z - gk kl.2 z) ∂(volume.restrict C)) =
        (∫ z, η.val z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val z *
          (vk kl.1 z-vk kl.2 z)^2 ∂(volume.restrict C)) -
        2 * (∫ z, η.val z * (vk kl.1 z-vk kl.2 z) *
          inner ℝ (PParabolic.Equation.pFlux p (a z + gk kl.1 z)-PParabolic.Equation.pFlux p (a z + gk kl.2 z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val z) ∂(volume.restrict C)) := by
    intro η
    have hid := source_cutoff_identity_for_eventual_equations hn p hV hC hC'
      hCC' hC'V hh0 hbuffer hκ hκc hκs hκn hκi a r vk gk N henergyV haC' hvk₂C' hweakV η
    have hfirst : ∀ᶠ kl : ℕ × ℕ in atTop ×ˢ atTop, N ≤ kl.1 :=
      Filter.tendsto_fst.eventually (Filter.eventually_atTop.2 ⟨N,fun _ h => h⟩)
    have hsecond : ∀ᶠ kl : ℕ × ℕ in atTop ×ˢ atTop, N ≤ kl.2 :=
      Filter.tendsto_snd.eventually (Filter.eventually_atTop.2 ⟨N,fun _ h => h⟩)
    filter_upwards [hfirst,hsecond] with kl hk₁ hk₂
    exact hid kl.1 kl.2 hk₁ hk₂
  have henergyC (k : ℕ) : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p C (vk k) (gk k) := by
    refine ⟨(henergy k).1.mono_measure (Measure.restrict_mono hCQ le_rfl),
      (henergy k).2.1.mono_measure (Measure.restrict_mono hCQ le_rfl),?_⟩
    intro D hD hDc b T hbT hsub
    exact (henergy k).2.2 D hD hDc b T hbT (hsub.trans hCQ)
  have haC : MemLp a p.q (volume.restrict C) :=
    ha.mono_measure (Measure.restrict_mono hCQ le_rfl)
  have hvC : MemLp v p.q (volume.restrict C) :=
    hv.mono_measure (Measure.restrict_mono hCQ le_rfl)
  have hv₂C : MemLp v 2 (volume.restrict C) :=
    hv₂.mono_measure (Measure.restrict_mono hCQ le_rfl)
  have hvkC (k : ℕ) : MemLp (vk k) p.q (volume.restrict C) :=
    (hvk k).mono_measure (Measure.restrict_mono hCQ le_rfl)
  have hvk₂C (k : ℕ) : MemLp (vk k) 2 (volume.restrict C) :=
    (hvk₂ k).mono_measure (Measure.restrict_mono hCQ le_rfl)
  have hgC (k : ℕ) : MemLp (gk k) p.q (volume.restrict C) :=
    (hg k).mono_measure (Measure.restrict_mono hCQ le_rfl)
  have hboundC (k : ℕ) : ‖(hgC k).toLp (gk k)‖ ≤ B := by
    have hreal : (eLpNorm (gk k) p.q (volume.restrict C)).toReal ≤ B := by
      have hmono : eLpNorm (gk k) p.q (volume.restrict C) ≤
          eLpNorm (gk k) p.q (volume.restrict Q) :=
        eLpNorm_mono_measure (gk k) (Measure.restrict_mono hCQ le_rfl)
      have hQreal : (eLpNorm (gk k) p.q (volume.restrict Q)).toReal ≤ B := by
        simpa only [Lp.norm_toLp] using hgbound k
      exact (ENNReal.toReal_mono (hg k).eLpNorm_ne_top hmono).trans hQreal
    simpa only [Lp.norm_toLp] using hreal
  have hvlpC : Tendsto (fun k => eLpNorm (fun z => vk k z-v z) p.q
      (volume.restrict C)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hvlp
      (fun _ => zero_le)
    intro k
    exact eLpNorm_mono_measure _ (Measure.restrict_mono hCQ le_rfl)
  have hvl₂C : Tendsto (fun k => eLpNorm (fun z => vk k z-v z) 2
      (volume.restrict C)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hvl₂
      (fun _ => zero_le)
    intro k
    exact eLpNorm_mono_measure _ (Measure.restrict_mono hCQ le_rfl)
  have hmono := PParabolic.Regularity.Internal.Resolutivity.Argument.local_gradient_cauchy_of_cutoff_identity hn p
    (Q := C) (U := interior C) isOpen_interior interior_subset a v vk gk
    haC hvC hv₂C hvkC hvk₂C hgC B hboundC hvlpC hvl₂C henergyC hidentity
  have hKC : K ⊆ C := hKinterior.trans interior_subset
  refine ⟨hmono.1 K hK hKinterior, ?_, ?_⟩
  · intro k l
    exact hmono.2.1 k l |>.mono_measure (Measure.restrict_mono hKC le_rfl)
  · obtain ⟨M,hM⟩ := hmono.2.2
    refine ⟨M, fun k l => ?_⟩
    have hmonoNorm : eLpNorm
        (fun z => ‖a z + gk k z‖ + ‖a z + gk l z‖) p.q
        (volume.restrict K) ≤ eLpNorm
        (fun z => ‖a z + gk k z‖ + ‖a z + gk l z‖) p.q
        (volume.restrict C) :=
      eLpNorm_mono_measure _ (Measure.restrict_mono hKC le_rfl)
    exact (ENNReal.toReal_mono (hmono.2.1 k l |>.eLpNorm_ne_top) hmonoNorm).trans
      (hM k l)

end Wiener.Resolutivity.Argument
end
@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open Topology
open scoped ENNReal ContDiff Topology
open Wiener.LocalEnergy.Weak

namespace Wiener.Resolutivity.Argument

/-- The source's local eventual equations identify one gradient of the original
limit on the whole open set.  Local compact estimates then give strong gradient
and flux convergence and pass the equation to that same limit. -/
theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Argument.local_shifted_equation_limit_on_open {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {Q U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U) (hUQ : U ⊆ Q)
    (a : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (r : PParabolic.Space n × ℝ → ℝ)
    (vk : ℕ → PParabolic.Space n × ℝ → ℝ) (gk : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (v : PParabolic.Space n × ℝ → ℝ)
    (henergy : ∀ k, PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Q (vk k) (gk k))
    (ha : MemLp a p.q (volume.restrict Q))
    (hv : MemLp v p.q (volume.restrict Q))
    (hv₂ : MemLp v 2 (volume.restrict Q))
    (hvk : ∀ k, MemLp (vk k) p.q (volume.restrict Q))
    (hvk₂ : ∀ k, MemLp (vk k) 2 (volume.restrict Q))
    (hg : ∀ k, MemLp (gk k) p.q (volume.restrict Q))
    (B : ℝ) (hB : 0 ≤ B)
    (hgbound : ∀ k, ‖(hg k).toLp (gk k)‖ ≤ B)
    (hvlp : Tendsto (fun k => eLpNorm (fun z => vk k z-v z) p.q
      (volume.restrict Q)) atTop (𝓝 0))
    (hvl₂ : Tendsto (fun k => eLpNorm (fun z => vk k z-v z) 2
      (volume.restrict Q)) atTop (𝓝 0))
    (hweakLocal : ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ U →
      ∃ N : ℕ, ∀ k, N ≤ k → ∀ ψ : PParabolic.Analysis.smoothTestSubmodule U,
        tsupport ψ.val ⊆ K →
        Integrable (fun z => -vk k z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z +
          inner ℝ (PParabolic.Equation.pFlux p (a z + gk k z) - PParabolic.Equation.pFlux p (a z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z)) (volume.restrict U) ∧
        Integrable (fun z => r z * ψ.val z) (volume.restrict U) ∧
        (∫ z in U, -vk k z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z +
          inner ℝ (PParabolic.Equation.pFlux p (a z + gk k z) - PParabolic.Equation.pFlux p (a z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z)) =
        (∫ z in U, r z * ψ.val z)) :
    ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      AEStronglyMeasurable H (volume.restrict U) ∧
      PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U v H ∧
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ U →
        MemLp H p.q (volume.restrict K) ∧
        Tendsto (fun k => eLpNorm (fun z => gk k z-H z) p.q
          (volume.restrict K)) atTop (𝓝 0)) ∧
      (∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ k l,
        MemLp (fun z => PParabolic.Equation.pFlux p (a z + gk k z) - PParabolic.Equation.pFlux p (a z + gk l z))
          p.dual.q (volume.restrict Q) ∧
        (eLpNorm (fun z => PParabolic.Equation.pFlux p (a z + gk k z) - PParabolic.Equation.pFlux p (a z + gk l z))
          p.dual.q (volume.restrict Q)).toReal ≤ C₀) ∧
      (∀ η : PParabolic.Analysis.smoothTestSubmodule U,
        Tendsto (fun kl : ℕ × ℕ => ∫ z, η.val z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val z *
          (vk kl.1 z-vk kl.2 z)^2 ∂(volume.restrict Q))
          (atTop ×ˢ atTop) (𝓝 0) ∧
        Tendsto (fun kl : ℕ × ℕ => -2 * ∫ z, η.val z * (vk kl.1 z-vk kl.2 z) *
          inner ℝ (PParabolic.Equation.pFlux p (a z + gk kl.1 z)-PParabolic.Equation.pFlux p (a z + gk kl.2 z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val z) ∂(volume.restrict Q))
          (atTop ×ˢ atTop) (𝓝 0) ∧
        Tendsto (fun kl : ℕ × ℕ =>
          (∫ z, η.val z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val z *
            (vk kl.1 z-vk kl.2 z)^2 ∂(volume.restrict Q)) -
          2 * ∫ z, η.val z * (vk kl.1 z-vk kl.2 z) *
            inner ℝ (PParabolic.Equation.pFlux p (a z + gk kl.1 z)-PParabolic.Equation.pFlux p (a z + gk kl.2 z))
              (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val z) ∂(volume.restrict Q))
          (atTop ×ˢ atTop) (𝓝 0)) ∧
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ U →
        (∀ k l, MemLp (fun z => ‖a z + gk k z‖ + ‖a z + gk l z‖)
          p.q (volume.restrict K)) ∧
        ∃ M : ℝ, ∀ k l,
          (eLpNorm (fun z => ‖a z + gk k z‖ + ‖a z + gk l z‖)
            p.q (volume.restrict K)).toReal ≤ M) ∧
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ U →
        Tendsto (fun k => eLpNorm (fun z =>
          (PParabolic.Equation.pFlux p (a z + gk k z)-PParabolic.Equation.pFlux p (a z)) -
            (PParabolic.Equation.pFlux p (a z + H z)-PParabolic.Equation.pFlux p (a z))) p.dual.q
          (volume.restrict K)) atTop (𝓝 0)) ∧
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
        Integrable (fun z => -v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
          inner ℝ (PParabolic.Equation.pFlux p (a z + H z)-PParabolic.Equation.pFlux p (a z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z))
          (volume.restrict (tsupport φ.val)) ∧
        Integrable (fun z => r z * φ.val z)
          (volume.restrict (tsupport φ.val)) ∧
        (∫ z in U, -v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
          inner ℝ (PParabolic.Equation.pFlux p (a z + H z)-PParabolic.Equation.pFlux p (a z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) =
        (∫ z in U, r z * φ.val z) := by
  have hlocal := Wiener.Resolutivity.Argument.local_gradient_cauchy_from_local_source_equations hn p hU hUQ
    a r vk gk v henergy ha hv hv₂ hvk hvk₂ hg B hB hgbound hvlp hvl₂ hweakLocal
  have hbound : ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ U →
      ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ j, MemLp (gk j) p.q (volume.restrict K) ∧
        eLpNorm (gk j) p.q (volume.restrict K) ≤ ENNReal.ofReal C₀ := by
    intro K hK hKU
    refine ⟨B, hB, fun j => ?_⟩
    have hKQ : K ⊆ Q := hKU.trans hUQ
    let μle : volume.restrict K ≤ volume.restrict Q := Measure.restrict_mono hKQ le_rfl
    refine ⟨(hg j).mono_measure μle, ?_⟩
    have hreal : (eLpNorm (gk j) p.q (volume.restrict Q)).toReal ≤ B := by
      simpa only [Lp.norm_toLp] using hgbound j
    have hfinite := (hg j).eLpNorm_ne_top
    calc
      eLpNorm (gk j) p.q (volume.restrict K) ≤ eLpNorm (gk j) p.q (volume.restrict Q) :=
        eLpNorm_mono_measure _ μle
      _ = ENNReal.ofReal (eLpNorm (gk j) p.q (volume.restrict Q)).toReal :=
        (ENNReal.ofReal_toReal hfinite).symm
      _ ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal hreal
  have hCauchy : ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ U →
      Tendsto (fun ij : ℕ × ℕ =>
        (eLpNorm (fun z => gk ij.1 z-gk ij.2 z) p.q
          (volume.restrict K)).toReal)
        (atTop ×ˢ atTop) (𝓝 0) := fun K hK hKU => (hlocal K hK hKU).1
  obtain ⟨H,hHm,hglobal⟩ :=
    Wiener.Resolutivity.Argument.exists_global_strong_localLp_limit_of_cauchy p U hU gk hbound hCauchy
  have hRaw : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U v H := by
    have hvAEM : AEStronglyMeasurable v (volume.restrict U) :=
      hv.1.mono_measure (Measure.restrict_mono hUQ le_rfl)
    refine ⟨hvAEM,hHm,?_⟩
    intro D hD hDc b T hbT hsubset
    let K := closure (PParabolic.spaceTimeCylinder D b T)
    have hK_eq : closure (PParabolic.spaceTimeCylinder D b T) = closure D ×ˢ Set.Icc b T := by
      rw [PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo hbT.ne]
    have hK : IsCompact K := by
      dsimp [K]
      rw [hK_eq]
      exact hDc.prod isCompact_Icc
    have hKU : K ⊆ U := by
      dsimp [K]
      rw [hK_eq]
      exact hsubset
    have hKQ : K ⊆ Q := hKU.trans hUQ
    have hmu : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T ≤ volume.restrict K := by
      rw [show PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T = volume.restrict (PParabolic.spaceTimeCylinder D b T) by
        rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]; rfl]
      exact Measure.restrict_mono subset_closure le_rfl
    have hmuQ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T ≤ volume.restrict Q :=
      hmu.trans (Measure.restrict_mono hKQ le_rfl)
    have hvCyl : MemLp v p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := hv.mono_measure hmuQ
    have hHCyl : MemLp H p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) :=
      (hglobal K hK hKU).1.mono_measure hmu
    have henergySeq : ∀ j, PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T
        (vk j) (gk j) := by
      intro j
      exact (henergy j).2.2 D hD hDc b T hbT (hsubset.trans hUQ)
    have hvlimCyl : Tendsto (fun j => eLpNorm (fun z => vk j z-v z) p.q
        (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hvlp
        (fun _ => zero_le)
      intro j
      exact eLpNorm_mono_measure _ hmuQ
    have hHstrongCyl : Tendsto (fun j => eLpNorm (fun z => gk j z-H z) p.q
        (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (hglobal K hK hKU).2 (fun _ => zero_le)
      intro j
      exact eLpNorm_mono_measure _ hmu
    exact Wiener.Resolutivity.Argument.limit_gradient_is_distributional_on_cylinder p D
      (hDc.isBounded.subset subset_closure) b T hbT vk gk v H henergySeq
      hvCyl hHCyl hvlimCyl hHstrongCyl
  have hfluxBase := PParabolic.Regularity.Internal.Resolutivity.Argument.local_flux_bound_and_cutoff_rhs hn p hU hUQ a v vk gk
    ha hv hv₂ hvk hvk₂ hg B hgbound hvlp hvl₂ henergy (0 : PParabolic.Analysis.smoothTestSubmodule U)
  refine ⟨H,hHm,hRaw,hglobal,?_,?_,?_,?_,?_⟩
  · exact hfluxBase.1
  · intro η
    have hfluxSource := PParabolic.Regularity.Internal.Resolutivity.Argument.local_flux_bound_and_cutoff_rhs hn p hU hUQ a v vk gk
      ha hv hv₂ hvk hvk₂ hg B hgbound hvlp hvl₂ henergy η
    exact ⟨hfluxSource.2.1,hfluxSource.2.2.1,hfluxSource.2.2.2⟩
  · intro K hK hKU
    exact ⟨(hlocal K hK hKU).2.1,(hlocal K hK hKU).2.2⟩
  · intro K hK hKU
    let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict K
    have hKQ : K ⊆ Q := hKU.trans hUQ
    let μleQ : μ ≤ volume.restrict Q := Measure.restrict_mono hKQ le_rfl
    have hA : MemLp a p.q μ := ha.mono_measure μleQ
    have hG (j : ℕ) : MemLp (gk j) p.q μ := hg j |>.mono_measure μleQ
    have hH : MemLp H p.q μ := (hglobal K hK hKU).1
    have hHstrong := (hglobal K hK hKU).2
    have hshift := Wiener.Resolutivity.Argument.shifted_flux_tendsto_of_gradient_tendsto hn p a gk H
      hA hG hH hHstrong
    apply hshift.congr'
    filter_upwards [] with j
    apply eLpNorm_congr_ae
    filter_upwards [] with z
    simp [sub_sub_sub_cancel_right]
  · intro φ
    let K := tsupport φ.val
    let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict K
    have hK : IsCompact K := φ.property.2.1
    have hKU : K ⊆ U := φ.property.2.2
    have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
    let : IsFiniteMeasure μ := this
    have μleU : μ ≤ volume.restrict U := Measure.restrict_mono hKU le_rfl
    have μleQ : μ ≤ volume.restrict Q := Measure.restrict_mono (hKU.trans hUQ) le_rfl
    have hVseq (j : ℕ) : MemLp (vk j) p.q μ := (hvk j).mono_measure μleQ
    have hVm : MemLp v p.q μ := hv.mono_measure μleQ
    have hVl : Tendsto (fun j => eLpNorm (fun z => vk j z-v z) p.q μ)
        atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hvlp
        (fun _ => zero_le)
      intro j
      exact eLpNorm_mono_measure _ μleQ
    have hA : MemLp a p.q μ := ha.mono_measure μleQ
    have hG (j : ℕ) : MemLp (gk j) p.q μ := (hg j).mono_measure μleQ
    have hH : MemLp H p.q μ := (hglobal K hK hKU).1
    have hHstrong := (hglobal K hK hKU).2
    let Fk : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun j z =>
      PParabolic.Equation.pFlux p (a z+gk j z)-PParabolic.Equation.pFlux p (a z)
    let F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
      PParabolic.Equation.pFlux p (a z+H z)-PParabolic.Equation.pFlux p (a z)
    have hFk (j : ℕ) : MemLp (Fk j) p.dual.q μ :=
      (PParabolic.Equation.Internal.memLp_pFlux p (hA.add (hG j))).sub (PParabolic.Equation.Internal.memLp_pFlux p hA)
    have hF : MemLp F p.dual.q μ :=
      (PParabolic.Equation.Internal.memLp_pFlux p (hA.add hH)).sub (PParabolic.Equation.Internal.memLp_pFlux p hA)
    have hFl : Tendsto (fun j => eLpNorm (fun z => Fk j z-F z) p.dual.q μ)
        atTop (𝓝 0) := by
      have h := Wiener.Resolutivity.Argument.shifted_flux_tendsto_of_gradient_tendsto hn p a gk H hA hG hH hHstrong
      apply h.congr'
      filter_upwards [] with j
      apply eLpNorm_congr_ae
      filter_upwards [] with z
      simp [Fk,F,sub_sub_sub_cancel_right]
    have hψt : MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val)
        (ENNReal.ofReal p.conjugate) μ :=
      (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative φ.property.1 φ.property.2.1
        (ENNReal.ofReal p.conjugate) volume).restrict K
    have hψx : MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val) p.q μ :=
      (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient φ.property.1 φ.property.2.1 p.q volume).restrict K
    obtain ⟨N,hweakK⟩ := hweakLocal K hK hKU
    let : ENNReal.HolderConjugate p.q (ENNReal.ofReal p.conjugate) :=
      (Real.HolderConjugate.conjExponent p.one_lt).ennrealOfReal
    have hrψ : Integrable (fun z => r z * φ.val z) μ := by
      have hsupp : tsupport φ.val ⊆ K := by rfl
      have h := (hweakK N le_rfl φ hsupp).2.1.mono_measure μleU
      exact h
    have htime : Integrable (fun z => -v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z) μ :=
      (hVm.neg).integrable_mul hψt
    have hfluxInt : Integrable (fun z => inner ℝ (F z)
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) μ := PParabolic.Analysis.Internal.integrable_dual_inner p hF hψx
    have hlimitIntegrable : Integrable (fun z => -v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
        inner ℝ (F z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) μ := htime.add hfluxInt
    have hzeroL (z : PParabolic.Space n × ℝ) (hz : z ∉ K) :
        -v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
          inner ℝ (F z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z) = 0 := by
      rw [Wiener.Resolutivity.Argument.testTimeDerivative_eq_zero_of_notMem_tsupport φ.val hz,
        Wiener.Resolutivity.Argument.testSpatialGradient_eq_zero_of_notMem_tsupport φ.val hz]
      simp
    have hzeroR (z : PParabolic.Space n × ℝ) (hz : z ∉ K) : r z * φ.val z = 0 := by
      simp [Wiener.Resolutivity.Argument.testValue_eq_zero_of_notMem_tsupport φ.val hz]
    have hweakμ : ∀ᶠ j in atTop,
        Integrable (fun z => -vk j z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
          inner ℝ (Fk j z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) μ ∧
        (∫ z, -vk j z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
          inner ℝ (Fk j z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z) ∂μ) =
        ∫ z, r z * φ.val z ∂μ := by
      filter_upwards [Filter.eventually_atTop.2 ⟨N,fun j hj => hj⟩] with j hj
      have hsupp : tsupport φ.val ⊆ K := by rfl
      have hsource := hweakK j hj φ hsupp
      have hleftInt := hsource.1.mono_measure μleU
      have hrightInt := hsource.2.1.mono_measure μleU
      have hleftZero (z : PParabolic.Space n × ℝ) (hz : z ∉ K) :
          -vk j z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
            inner ℝ (Fk j z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z) = 0 := by
        rw [Wiener.Resolutivity.Argument.testTimeDerivative_eq_zero_of_notMem_tsupport φ.val hz,
          Wiener.Resolutivity.Argument.testSpatialGradient_eq_zero_of_notMem_tsupport φ.val hz]
        simp [Fk]
      have hleftSet : (∫ z in U, -vk j z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
          inner ℝ (Fk j z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z) ∂volume) =
          ∫ z, -vk j z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
            inner ℝ (Fk j z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z) ∂μ := by
        calc
          _ = ∫ z in K, -vk j z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
              inner ℝ (Fk j z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z) ∂volume :=
            Wiener.Resolutivity.Argument.integral_compact_support_set_eq hKU _ hleftZero
          _ = ∫ z, -vk j z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
              inner ℝ (Fk j z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z) ∂volume := by
            have hu := Wiener.Resolutivity.Argument.integral_compact_support_set_eq (K := K) (U := Set.univ)
              (subset_univ K) _ hleftZero
            calc
              _ = ∫ z in Set.univ, -vk j z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
                  inner ℝ (Fk j z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z) ∂volume := hu.symm
              _ = _ := setIntegral_univ
          _ = _ := Wiener.Resolutivity.Argument.integral_volume_eq_restrict_of_supported hK.measurableSet _
            hleftZero hleftInt
      have hrightSet : (∫ z in U, r z * φ.val z ∂volume) =
          ∫ z, r z * φ.val z ∂μ := by
        calc
          _ = ∫ z in K, r z * φ.val z ∂volume :=
            Wiener.Resolutivity.Argument.integral_compact_support_set_eq hKU _ hzeroR
          _ = ∫ z in Set.univ, r z * φ.val z ∂volume := by
            have hu := Wiener.Resolutivity.Argument.integral_compact_support_set_eq (K := K) (U := Set.univ)
              (subset_univ K) _ hzeroR
            exact hu.symm
          _ = ∫ z, r z * φ.val z ∂volume := setIntegral_univ
          _ = _ := Wiener.Resolutivity.Argument.integral_volume_eq_restrict_of_supported hK.measurableSet _
            hzeroR hrightInt
      have heq : (∫ z in U, -vk j z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
          inner ℝ (Fk j z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z) ∂volume) =
          ∫ z in U, r z * φ.val z ∂volume := by
        simpa only [Fk] using hsource.2.2
      exact ⟨by simpa only [Fk] using hleftInt,
        by rw [← hleftSet, ← hrightSet]; exact heq⟩
    have hpsiTinf : MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val) ∞ μ :=
      (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative φ.property.1 φ.property.2.1 ∞ volume).restrict K
    have hpass := Wiener.Resolutivity.Argument.pass_eventual_shifted_equation_to_limit p vk v Fk F
      (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val) (fun z => r z*φ.val z)
      hVseq hVm hVl hFk hF hFl hpsiTinf hψx hrψ hweakμ
    have hsetU : (∫ z in U, -v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
        inner ℝ (F z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z) ∂volume) =
      ∫ z, -v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
        inner ℝ (F z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z) ∂μ := by
      calc
        _ = ∫ z in K, -v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
            inner ℝ (F z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z) ∂volume :=
          Wiener.Resolutivity.Argument.integral_compact_support_set_eq hKU _ hzeroL
        _ = ∫ z in Set.univ, -v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
            inner ℝ (F z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z) ∂volume := by
          have hu := Wiener.Resolutivity.Argument.integral_compact_support_set_eq (K := K) (U := Set.univ)
            (subset_univ K) _ hzeroL
          exact hu.symm
        _ = ∫ z, -v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
            inner ℝ (F z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z) ∂volume := setIntegral_univ
        _ = _ := Wiener.Resolutivity.Argument.integral_volume_eq_restrict_of_supported hK.measurableSet _
          hzeroL hlimitIntegrable
    have hrightSet : (∫ z in U, r z*φ.val z ∂volume) =
        ∫ z, r z*φ.val z ∂μ := by
      calc
        _ = ∫ z in K, r z*φ.val z ∂volume :=
          Wiener.Resolutivity.Argument.integral_compact_support_set_eq hKU _ hzeroR
        _ = ∫ z in Set.univ, r z*φ.val z ∂volume := by
          have hu := Wiener.Resolutivity.Argument.integral_compact_support_set_eq (K := K) (U := Set.univ)
            (subset_univ K) _ hzeroR
          exact hu.symm
        _ = ∫ z, r z*φ.val z ∂volume := setIntegral_univ
        _ = _ := Wiener.Resolutivity.Argument.integral_volume_eq_restrict_of_supported hK.measurableSet _
          hzeroR hrψ
    exact ⟨hlimitIntegrable,hpass.1,
      by simpa only [Fk,F] using (hsetU.trans (hpass.2.trans hrightSet.symm))⟩

end Wiener.Resolutivity.Argument
end

