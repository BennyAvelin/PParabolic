/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialTwoSlabKernelContinuity
public import PParabolic.Capacity.Infrastructure.Necessity.FiniteCubeUnionTerminalMass
import PParabolic.Capacity.Infrastructure.Necessity.BoxUnionSymmetricTimeConvolutionPinned
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Wiener.Necessity

/-- A finite measure with no mass on a selected terminal slice gives vanishing
    mass to the shrinking closed collars immediately below that slice. -/
private theorem finite_measure_terminal_collar_tendsto_zero
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (C : Set X) (hC : MeasurableSet C) (time : X → ℝ) (htime : Measurable time)
    (T : ℝ) (hzero : μ (C ∩ time ⁻¹' ({T} : Set ℝ)) = 0) :
    Tendsto (fun h : ℝ => μ (C ∩ time ⁻¹' Set.Icc (T-2*h) T))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let A : ℕ → Set X := fun n => C ∩ time ⁻¹' Set.Icc (T-1/((n:ℝ)+1)) T
  have hA (n : ℕ) : NullMeasurableSet (A n) μ :=
    (hC.inter (measurableSet_Icc.preimage htime)).nullMeasurableSet
  have hmono : Antitone A := by
    intro n m hnm x hx
    have hn : (0:ℝ) < (n:ℝ)+1 := by positivity
    have hnm' : (n:ℝ)+1 ≤ (m:ℝ)+1 := by exact_mod_cast Nat.add_le_add_right hnm 1
    have hdiv := one_div_le_one_div_of_le hn hnm'
    exact ⟨hx.1, by constructor <;> linarith [hx.2.1,hx.2.2]⟩
  have hlimit : Tendsto (fun n : ℕ => T - 1/((n:ℝ)+1)) atTop (𝓝 T) := by
    simpa using tendsto_const_nhds.sub
      (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0))
  have hi : (⋂ n, A n) = C ∩ time ⁻¹' ({T} : Set ℝ) := by
    ext x
    constructor
    · intro hx
      have hxn := fun n => mem_iInter.mp hx n
      have hlo : T ≤ time x := le_of_tendsto hlimit (Eventually.of_forall fun n => (hxn n).2.1)
      exact ⟨(hxn 0).1, le_antisymm (hxn 0).2.2 hlo⟩
    · rintro ⟨hx,hT⟩
      have heq : time x = T := hT
      apply mem_iInter.mpr
      intro n
      refine ⟨hx, ?_⟩
      change time x ∈ Set.Icc (T-1/((n:ℝ)+1)) T
      rw [heq]
      have hd : 0 ≤ 1/((n:ℝ)+1) := by positivity
      constructor <;> linarith
  have hseq := tendsto_measure_iInter_atTop hA hmono ⟨0,measure_ne_top μ _⟩
  rw [hi,hzero] at hseq
  apply tendsto_order.mpr
  constructor
  · intro b hb
    exact Eventually.of_forall fun _ => lt_of_lt_of_le hb bot_le
  · intro b hb
    obtain ⟨n,hn⟩ := (hseq.eventually (gt_mem_nhds hb)).exists
    have hδ : 0 < 1/((n:ℝ)+1)/2 := by positivity
    filter_upwards [(eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with h hh hpos
    have hsub : C ∩ time ⁻¹' Set.Icc (T-2*h) T ⊆ A n := by
      intro x hx
      refine ⟨hx.1, ?_⟩
      constructor <;> linarith [hx.2.1,hx.2.2]
    exact lt_of_le_of_lt (measure_mono hsub) hn
/-- Finitely many vanishing terminal collars have vanishing union mass. -/
private theorem finite_measure_finite_terminal_collars_tendsto_zero
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {ι : Type*} [Fintype ι] (C : ι → Set X) (hC : ∀ i, MeasurableSet (C i))
    (time : X → ℝ) (htime : Measurable time) (T : ι → ℝ)
    (hzero : ∀ i, μ (C i ∩ time ⁻¹' ({T i} : Set ℝ)) = 0) :
    Tendsto (fun h : ℝ => μ (⋃ i, C i ∩ time ⁻¹' Set.Icc (T i-2*h) (T i)))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  classical
  have hsum : Tendsto (fun h : ℝ => ∑ i, μ (C i ∩ time ⁻¹' Set.Icc (T i-2*h) (T i)))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (tendsto_finsetSum Finset.univ (fun i _ =>
      finite_measure_terminal_collar_tendsto_zero μ (C i) (hC i) time htime (T i) (hzero i)))
  apply tendsto_order.mpr
  constructor
  · intro b hb
    exact Eventually.of_forall fun _ => lt_of_lt_of_le hb bot_le
  · intro b hb
    filter_upwards [hsum.eventually (gt_mem_nhds hb)] with h hh
    exact lt_of_le_of_lt (measure_iUnion_fintype_le μ _) hh

/-- The collar limit requires finiteness only on the spatial carrier C. -/
private theorem terminal_collar_tendsto_zero_of_finite_carrier
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (C : Set X) (hC : MeasurableSet C) (hfinite : μ C ≠ ∞)
    (time : X → ℝ) (htime : Measurable time) (T : ℝ)
    (hzero : μ (C ∩ time ⁻¹' ({T} : Set ℝ)) = 0) :
    Tendsto (fun h : ℝ => μ (C ∩ time ⁻¹' Set.Icc (T-2*h) T))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let ν := μ.restrict C
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hfinite
  have hνzero : ν (C ∩ time ⁻¹' ({T} : Set ℝ)) = 0 := by
    rw [Measure.restrict_eq_self _ Set.inter_subset_left]
    exact hzero
  have ht := finite_measure_terminal_collar_tendsto_zero ν C hC time htime T hνzero
  have heq : (fun h : ℝ => ν (C ∩ time ⁻¹' Set.Icc (T-2*h) T)) =
      (fun h : ℝ => μ (C ∩ time ⁻¹' Set.Icc (T-2*h) T)) := by
    funext h
    exact Measure.restrict_eq_self _ Set.inter_subset_left
  rw [heq] at ht
  exact ht

/-- Finitely many locally finite carriers have a vanishing union of terminal collars. -/
private theorem finite_union_terminal_collars_tendsto_zero
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {ι : Type*} [Fintype ι] (C : ι → Set X) (hC : ∀ i, MeasurableSet (C i))
    (hfinite : ∀ i, μ (C i) ≠ ∞)
    (time : X → ℝ) (htime : Measurable time) (T : ι → ℝ)
    (hzero : ∀ i, μ (C i ∩ time ⁻¹' ({T i} : Set ℝ)) = 0) :
    Tendsto (fun h : ℝ => μ (⋃ i, C i ∩ time ⁻¹' Set.Icc (T i-2*h) (T i)))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  classical
  have hsum : Tendsto (fun h : ℝ => ∑ i, μ (C i ∩ time ⁻¹' Set.Icc (T i-2*h) (T i)))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (tendsto_finsetSum Finset.univ (fun i _ =>
      terminal_collar_tendsto_zero_of_finite_carrier μ (C i) (hC i) (hfinite i)
        time htime (T i) (hzero i)))
  apply tendsto_order.mpr
  constructor
  · intro b hb
    exact Eventually.of_forall fun _ => lt_of_lt_of_le hb bot_le
  · intro b hb
    filter_upwards [hsum.eventually (gt_mem_nhds hb)] with h hh
    exact lt_of_le_of_lt (measure_iUnion_fintype_le μ _) hh

/-- A lower bound off a measurable exceptional set controls the integral by
    the mass remaining outside that set. -/
private theorem integral_lower_bound_outside_exception
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (B : Set X) (hB : MeasurableSet B) (f : X → ℝ) (c : ℝ)
    (hf : Integrable f μ) (hnonneg : ∀ x, 0 ≤ f x)
    (hlower : ∀ x ∉ B, c ≤ f x) :
    c * (μ.real univ - μ.real B) ≤ ∫ x, f x ∂μ := by
  have hi : Integrable (Bᶜ.indicator (fun _ => c)) μ :=
    (integrable_const c).indicator hB.compl
  have hle : Bᶜ.indicator (fun _ => c) ≤ᵐ[μ] f := by
    filter_upwards with x
    by_cases hx : x ∈ B
    · simpa [hx] using hnonneg x
    · simpa [hx] using hlower x hx
  have h := integral_mono_ae hi hf hle
  rw [integral_indicator hB.compl, integral_const] at h
  have hd : μ.real Bᶜ = μ.real univ - μ.real B := by
    have he : (Set.univ : Set X) \ B = Bᶜ := by ext x; simp
    rw [← he]
    exact measureReal_sdiff (Set.subset_univ B) hB
  have hr : (μ.restrict Bᶜ).real univ = μ.real Bᶜ := by
    simp only [Measure.real_def, Measure.restrict_apply_univ]
  rw [hr,hd] at h
  simpa [smul_eq_mul, mul_comm] using h

/-- The fixed exceptional-set estimate passes to the lower limit when the
    exceptional-set mass vanishes and the family is uniformly bounded. -/
private theorem liminf_integral_lower_bound_of_vanishing_exception
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (B : ℝ → Set X) (hB : ∀ h, MeasurableSet (B h))
    (hsmall : Tendsto (fun h => μ (B h)) (𝓝[>] (0:ℝ)) (𝓝 0))
    (f : ℝ → X → ℝ) (c M : ℝ) (hc : 0 ≤ c)
    (hf : ∀ h, 0 < h → Integrable (f h) μ)
    (hbound : ∀ h, 0 < h → ∀ x, 0 ≤ f h x ∧ f h x ≤ M)
    (hlower : ∀ h, 0 < h → ∀ x, x ∉ B h → c ≤ f h x) :
    c * μ.real univ ≤ Filter.liminf (fun h => ∫ x, f h x ∂μ) (𝓝[>] (0:ℝ)) := by
  let g : ℝ → ℝ := fun h => c * (μ.real univ - μ.real (B h))
  let I : ℝ → ℝ := fun h => ∫ x, f h x ∂μ
  have hreal : Tendsto (fun h => μ.real (B h)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hh := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hsmall
    simpa [Measure.real_def, Function.comp_def] using hh
  have hg : Tendsto g (𝓝[>] (0:ℝ)) (𝓝 (c * μ.real univ)) := by
    simpa [g] using tendsto_const_nhds.mul (tendsto_const_nhds.sub hreal)
  have hgb : IsBoundedUnder (· ≥ ·) (𝓝[>] (0:ℝ)) g := by
    apply Filter.isBoundedUnder_of
    refine ⟨0, ?_⟩
    intro h
    dsimp [g]
    have hm : μ.real (B h) ≤ μ.real univ := measureReal_mono (Set.subset_univ _)
    exact mul_nonneg hc (sub_nonneg.mpr hm)
  have hIb : IsCoboundedUnder (· ≥ ·) (𝓝[>] (0:ℝ)) I := by
    apply Filter.isCoboundedUnder_ge_of_eventually_le _
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hi := integral_mono_ae (hf h hh) (integrable_const M)
      (Eventually.of_forall fun x => (hbound h hh x).2)
    simpa [I, integral_const, smul_eq_mul] using hi
  have hle : ∀ᶠ h in 𝓝[>] (0:ℝ), g h ≤ I h := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact integral_lower_bound_outside_exception μ
      (B h) (hB h) (f h) c (hf h hh) (fun x => (hbound h hh x).1) (hlower h hh)
  have h := Filter.liminf_le_liminf hle hgb hIb
  rw [hg.liminf_eq] at h
  exact h

/-- An energy upper estimate with a vanishing error bounds the same lower
    limit that is controlled by the vanishing-exception argument. -/
private theorem liminf_integral_height_energy_abstract
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (B : ℝ → Set X) (hB : ∀ h, MeasurableSet (B h))
    (hsmall : Tendsto (fun h => μ (B h)) (𝓝[>] (0:ℝ)) (𝓝 0))
    (f : ℝ → X → ℝ) (c M E : ℝ) (hc : 0 ≤ c)
    (hf : ∀ h, 0 < h → Integrable (f h) μ)
    (hbound : ∀ h, 0 < h → ∀ x, 0 ≤ f h x ∧ f h x ≤ M)
    (hlower : ∀ h, 0 < h → ∀ x, x ∉ B h → c ≤ f h x)
    (err : ℝ → ℝ) (herr : Tendsto err (𝓝[>] (0:ℝ)) (𝓝 0))
    (henergy : ∀ᶠ h in 𝓝[>] (0:ℝ), (∫ x, f h x ∂μ) ≤ E + err h) :
    c * μ.real univ ≤ Filter.liminf (fun h => ∫ x, f h x ∂μ) (𝓝[>] (0:ℝ)) ∧
      Filter.liminf (fun h => ∫ x, f h x ∂μ) (𝓝[>] (0:ℝ)) ≤ E := by
  have hlower' := liminf_integral_lower_bound_of_vanishing_exception μ B hB hsmall
    f c M hc hf hbound hlower
  refine ⟨hlower', ?_⟩
  apply le_of_forall_pos_le_add
  intro ε hε
  have hb : IsBoundedUnder (· ≥ ·) (𝓝[>] (0:ℝ)) (fun h => ∫ x, f h x ∂μ) := by
    apply Filter.isBoundedUnder_of_eventually_ge
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact integral_nonneg (fun x => (hbound h hh x).1)
  apply Filter.liminf_le_of_frequently_le ?_ hb
  apply Eventually.frequently
  filter_upwards [henergy, herr.eventually (gt_mem_nhds hε)] with h he hr
  linarith

/-- The abstract height test, including its quantitative mass conclusion. -/
private theorem liminf_integral_height_mass_abstract
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (B : ℝ → Set X) (hB : ∀ h, MeasurableSet (B h))
    (hsmall : Tendsto (fun h => μ (B h)) (𝓝[>] (0:ℝ)) (𝓝 0))
    (f : ℝ → X → ℝ) (a M E : ℝ) (ha : 0 < a)
    (hf : ∀ h, 0 < h → Integrable (f h) μ)
    (hbound : ∀ h, 0 < h → ∀ x, 0 ≤ f h x ∧ f h x ≤ M)
    (hlower : ∀ h, 0 < h → ∀ x, x ∉ B h → a/4 ≤ f h x)
    (err : ℝ → ℝ) (herr : Tendsto err (𝓝[>] (0:ℝ)) (𝓝 0))
    (henergy : ∀ᶠ h in 𝓝[>] (0:ℝ), (∫ x, f h x ∂μ) ≤ E + err h) :
    (a/4) * μ.real univ ≤ Filter.liminf (fun h => ∫ x, f h x ∂μ) (𝓝[>] (0:ℝ)) ∧
      Filter.liminf (fun h => ∫ x, f h x ∂μ) (𝓝[>] (0:ℝ)) ≤ E ∧
      μ.real univ ≤ (4/a) * E := by
  obtain ⟨hl,hu⟩ := liminf_integral_height_energy_abstract μ B hB hsmall f (a/4) M E
    (by positivity) hf hbound hlower err herr henergy
  refine ⟨hl,hu,?_⟩
  have h := hl.trans hu
  have hdiv : μ.real univ ≤ 4*E/a := (le_div_iff₀ ha).2 (by nlinarith)
  simpa [div_mul_eq_mul_div] using hdiv

/-- A finite cover by time slabs turns the collar-free lower bounds into the
    complete abstract height-mass estimate. -/
private theorem finite_slab_height_mass_abstract
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {ι : Type*} [Fintype ι] (C : ι → Set X) (hC : ∀ i, MeasurableSet (C i))
    (time : X → ℝ) (htime : Measurable time) (s T : ι → ℝ)
    (hcover : ∀ x, ∃ i, x ∈ C i ∧ time x ∈ Set.Icc (s i) (T i))
    (hzero : ∀ i, μ (C i ∩ time ⁻¹' ({T i} : Set ℝ)) = 0)
    (f : ℝ → X → ℝ) (a M E : ℝ) (ha : 0 < a)
    (hf : ∀ h, 0 < h → Integrable (f h) μ)
    (hbound : ∀ h, 0 < h → ∀ x, 0 ≤ f h x ∧ f h x ≤ M)
    (hlower : ∀ h, 0 < h → ∀ i x, x ∈ C i → time x ∈ Set.Icc (s i) (T i-2*h) →
      a/4 ≤ f h x)
    (err : ℝ → ℝ) (herr : Tendsto err (𝓝[>] (0:ℝ)) (𝓝 0))
    (henergy : ∀ᶠ h in 𝓝[>] (0:ℝ), (∫ x, f h x ∂μ) ≤ E + err h) :
    (∀ i, Tendsto (fun h : ℝ => μ (C i ∩ time ⁻¹' Set.Icc (T i-2*h) (T i)))
      (𝓝[>] (0:ℝ)) (𝓝 0)) ∧
    (a/4) * μ.real univ ≤ Filter.liminf (fun h => ∫ x, f h x ∂μ) (𝓝[>] (0:ℝ)) ∧
    Filter.liminf (fun h => ∫ x, f h x ∂μ) (𝓝[>] (0:ℝ)) ≤ E ∧
    μ.real univ ≤ (4/a) * E := by
  classical
  let B : ℝ → Set X := fun h => ⋃ i, C i ∩ time ⁻¹' Set.Icc (T i-2*h) (T i)
  have hB : ∀ h, MeasurableSet (B h) := by
    intro h
    exact MeasurableSet.iUnion (fun i => (hC i).inter (measurableSet_Icc.preimage htime))
  have hsmall : Tendsto (fun h => μ (B h)) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    finite_measure_finite_terminal_collars_tendsto_zero μ C hC time htime T hzero
  have hbelow : ∀ h, 0 < h → ∀ x, x ∉ B h → a/4 ≤ f h x := by
    intro h hh x hx
    obtain ⟨i, hi, ht⟩ := hcover x
    have hnot : x ∉ C i ∩ time ⁻¹' Set.Icc (T i-2*h) (T i) := by
      intro hx'
      exact hx (mem_iUnion.mpr ⟨i,hx'⟩)
    have htupper : time x ≤ T i-2*h := by
      by_contra hn
      have hm : x ∈ C i ∩ time ⁻¹' Set.Icc (T i-2*h) (T i) :=
        ⟨hi,⟨le_of_not_ge hn,ht.2⟩⟩
      exact hnot hm
    exact hlower h hh i x hi ⟨ht.1,htupper⟩
  refine ⟨fun i => finite_measure_terminal_collar_tendsto_zero μ (C i) (hC i)
    time htime (T i) (hzero i), ?_⟩
  exact liminf_integral_height_mass_abstract μ B hB hsmall f a M E ha hf hbound
    hbelow err herr henergy

end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener
open scoped Topology ENNReal
open Wiener.Comparison Wiener.LocalEnergy.Weak
namespace Wiener.Necessity

/-- The actual Riesz measure of the union has vanishing collars at each
    selected terminal slice. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.finite_cube_union_actual_terminal_collar
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) (N : ℕ) (x0 : Fin N → PParabolic.Space n)
    (r s T : Fin N → ℝ) (hr : ∀ j, 0 < r j) (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j))) :
    let U := PParabolic.Capacity.continuation d
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    let C : Fin N → Set (PParabolic.Space n) := fun j =>
      Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j))
    ∃ μ : Measure U, IsLocallyFiniteMeasure μ ∧ μ.Regular ∧
      (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U P G ∧ ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val) (volume.restrict U) ∧
          (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val z) = ∫ z : U, φ.val z.val ∂μ) ∧
      (∀ j, μ (Subtype.val ⁻¹' (C j ×ˢ ({T j} : Set ℝ))) = 0) ∧
      μ (Subtype.val ⁻¹' d.compactSet) < ∞ ∧
      (∀ ν : Measure U, IsLocallyFiniteMeasure ν → ν.Regular →
        (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U P G ∧ ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val) (volume.restrict U) ∧
            (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val z) = ∫ z : U, φ.val z.val ∂ν) → ν = μ) ∧
      (∀ j, Tendsto (fun h : ℝ => μ (Subtype.val ⁻¹'
        (C j ×ˢ Icc (T j-2*h) (T j)))) (𝓝[>] (0:ℝ)) (𝓝 0)) ∧
      Tendsto (fun h : ℝ => μ (⋃ j : Fin N, Subtype.val ⁻¹'
        (C j ×ˢ Icc (T j-2*h) (T j)))) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  classical
  let U := PParabolic.Capacity.continuation d
  let C : Fin N → Set (PParabolic.Space n) := fun j =>
    Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j))
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  obtain ⟨_hraw,_hbal,_hcontact,μ,hμ,_huniq⟩ :=
    PParabolic.Capacity.Internal.Necessity.finite_cube_union_potential_contact_terminal_mass hn p hp d N x0 r s T hr hst hK
  let : IsLocallyFiniteMeasure μ := hμ.1
  refine ⟨μ,hμ.1,hμ.2.1,hμ.2.2.1,hμ.2.2.2,?_,?_,?_⟩
  · have hKcompact : IsCompact (Subtype.val ⁻¹' d.compactSet : Set U) := by
      apply (Topology.IsEmbedding.subtypeVal).isInducing.isCompact_preimage' d.isCompact
      intro z hz
      have hzQ := d.subset hz
      exact ⟨⟨z,⟨hzQ.1,hzQ.2.1⟩⟩,rfl⟩
    exact hKcompact.measure_lt_top
  · obtain ⟨μ₀,_hμ₀,hunique⟩ := (PParabolic.Capacity.Internal.Necessity.compactPotentialSource_weakRiesz hn p hp d).2.2.2.2
    have heq : μ = μ₀ := hunique μ ⟨hμ.1,hμ.2.1,hμ.2.2.1⟩
    intro ν hloc hreg hrep
    exact (hunique ν ⟨hloc,hreg,hrep⟩).trans heq.symm
  have hcols : ∀ j, Tendsto (fun h : ℝ => μ (Subtype.val ⁻¹'
      (C j ×ˢ Icc (T j-2*h) (T j)))) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    intro j
    let B : Set U := Subtype.val ⁻¹' (C j ×ˢ Icc (s j) (T j))
    let time : U → ℝ := fun z => z.val.2
    have hBmeas : MeasurableSet B := by
      apply MeasurableSet.preimage _ measurable_subtype_coe
      exact (isClosed_set_pi (fun i _ => isClosed_Icc)).measurableSet.prod measurableSet_Icc
    have hboxcompact : IsCompact (C j ×ˢ Icc (s j) (T j)) :=
      (isCompact_univ_pi (fun _ : Fin n => isCompact_Icc)).prod isCompact_Icc
    have hboxU : C j ×ˢ Icc (s j) (T j) ⊆ U := by
      intro z hz
      have hzK : z ∈ d.compactSet := by rw [hK]; exact mem_iUnion.mpr ⟨j,hz⟩
      have hzQ := d.subset hzK
      exact ⟨hzQ.1,hzQ.2.1⟩
    have hcompact : IsCompact B := by
      apply (Topology.IsEmbedding.subtypeVal).isInducing.isCompact_preimage' hboxcompact
      intro z hz
      exact ⟨⟨z,hboxU hz⟩,rfl⟩
    have hfinite : μ B ≠ ∞ := hcompact.measure_lt_top.ne
    have htime : Measurable time := measurable_snd.comp measurable_subtype_coe
    have hzero : μ (B ∩ time ⁻¹' ({T j} : Set ℝ)) = 0 := by
      apply le_antisymm _ bot_le
      apply le_trans (measure_mono ?_) (hμ.2.2.2 j).le
      intro z hz
      exact ⟨hz.1.1, hz.2⟩
    have hcollar := Wiener.Necessity.terminal_collar_tendsto_zero_of_finite_carrier μ B hBmeas hfinite
      time htime (T j) hzero
    apply hcollar.congr'
    have hδ : 0 < (T j-s j)/2 := by linarith [hst j]
    filter_upwards [(eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with h hh hpos
    congr 1
    ext z
    change (z.val.1 ∈ C j ∧ z.val.2 ∈ Icc (s j) (T j)) ∧
      z.val.2 ∈ Icc (T j-2*h) (T j) ↔
      z.val.1 ∈ C j ∧ z.val.2 ∈ Icc (T j-2*h) (T j)
    constructor
    · intro hz; exact ⟨hz.1.1,hz.2⟩
    · intro hz
      refine ⟨⟨hz.1,?_,hz.2.2⟩,hz.2⟩
      linarith [hz.2.1]
  refine ⟨hcols, ?_⟩
  have hsum : Tendsto (fun h : ℝ => ∑ j : Fin N, μ (Subtype.val ⁻¹'
      (C j ×ˢ Icc (T j-2*h) (T j)))) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (tendsto_finsetSum Finset.univ (fun j _ => hcols j))
  apply tendsto_order.mpr
  constructor
  · intro b hb
    exact Eventually.of_forall fun _ => lt_of_lt_of_le hb bot_le
  · intro b hb
    filter_upwards [hsum.eventually (gt_mem_nhds hb)] with h hh
    exact lt_of_le_of_lt (measure_iUnion_fintype_le μ _) hh

/-- The literal canonical potential is bounded by the obstacle height even
    outside its continuation cylinder, where its regularization is bottom. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.compactPotential_global_real_bounds
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) :
    ∀ z : PParabolic.Space n × ℝ,
      0 ≤ (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal ∧
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal ≤ d.height := by
  intro z
  by_cases hz : z ∈ PParabolic.Capacity.continuation d
  · exact (PParabolic.Capacity.Internal.Necessity.compactPotentialSource_weakRiesz hn p hp d).2.2.1 ⟨z,hz⟩
  · have hempty : IsEmpty {r : ℝ // 0 < r ∧ PParabolic.Analysis.Internal.Comparison.spaceTimeBall z r ⊆ PParabolic.Capacity.continuation d} := by
      refine ⟨fun r => ?_⟩
      exact hz (r.property.2 (PParabolic.Analysis.Internal.Comparison.mem_spaceTimeBall_self z r.property.1))
    have hbot : PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z = ⊥ := by
      change (⨆ r : {r : ℝ // 0 < r ∧ PParabolic.Analysis.Internal.Comparison.spaceTimeBall z r ⊆ PParabolic.Capacity.continuation d},
        PParabolic.Analysis.Internal.Comparison.ballInfimum (PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Capacity.continuation d) (PParabolic.Capacity.obstacle d)) z r.val) = ⊥
      exact iSup_of_empty _
    rw [hbot]
    simpa using d.height_pos.le

/-- The literal real compact potential is jointly measurable, including
    outside the continuation cylinder where it vanishes. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.compactPotential_global_real_measurable
    {n : ℕ} (p : PParabolic.Exponent) (d : PParabolic.CapacityDatum n) :
    Measurable (fun z : PParabolic.Space n × ℝ =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal) := by
  let U : Set (PParabolic.Space n × ℝ) := PParabolic.Capacity.continuation d
  let E : PParabolic.Space n × ℝ → EReal := PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d)
  have hU : IsOpen U := (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi
  have hE : LowerSemicontinuousOn E U :=
    PParabolic.Supersolutions.Internal.Comparison.pointwiseBalayage_lsc p d.radius d.bottom d.radius_pos (PParabolic.Capacity.obstacle d)
      (PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_bounds p d).1
  have hls : LowerSemicontinuous (fun z : U => E z.val) := by
    apply lowerSemicontinuousOn_univ_iff.mp
    exact hE.comp continuous_subtype_val.continuousOn (fun z _ => z.property)
  let f : U → ℝ := fun z => (E z.val).toReal
  have hf : Measurable f := hls.measurable.ereal_toReal
  let ext : PParabolic.Space n × ℝ → ℝ := Function.extend (Subtype.val : U → PParabolic.Space n × ℝ) f (fun _ => 0)
  have hext : Measurable ext :=
    (MeasurableEmbedding.subtype_coe hU.measurableSet).measurable_extend hf measurable_const
  have heq : ext = fun z => (E z).toReal := by
    funext z
    by_cases hz : z ∈ U
    · exact Subtype.coe_injective.extend_apply f (fun _ => 0) ⟨z,hz⟩
    · have he : ext z = 0 := by
        apply Function.extend_apply' _ _ _
        rintro ⟨x,heq⟩
        exact hz (heq ▸ x.property)
      have hempty : IsEmpty {r : ℝ // 0 < r ∧ PParabolic.Analysis.Internal.Comparison.spaceTimeBall z r ⊆ U} := by
        refine ⟨fun r => ?_⟩
        exact hz (r.property.2 (PParabolic.Analysis.Internal.Comparison.mem_spaceTimeBall_self z r.property.1))
      have hbot : E z = ⊥ := by
        change (⨆ r : {r : ℝ // 0 < r ∧ PParabolic.Analysis.Internal.Comparison.spaceTimeBall z r ⊆ U},
          PParabolic.Analysis.Internal.Comparison.ballInfimum (PParabolic.Supersolutions.Comparison.pointwiseReduction p U (PParabolic.Capacity.obstacle d)) z r.val) = ⊥
        exact iSup_of_empty _
      rw [he,hbot]
      rfl
  rw [← heq]
  exact hext

/-- A nonnegative unit-mass time kernel preserves joint measurability and
    the source range under each of two consecutive convolutions. -/
private theorem two_time_kernel_measurable_and_bounds
    {n : ℕ} (P : PParabolic.Space n × ℝ → ℝ) (hP : Measurable P) (a : ℝ) (_ha : 0 ≤ a)
    (hPbound : ∀ z, 0 ≤ P z ∧ P z ≤ a)
    (κ : ℝ → ℝ) (hk : Measurable κ) (hκ : Integrable κ) (hκnonneg : ∀ t, 0 ≤ κ t)
    (hκmass : ∫ t, κ t = 1) :
    let F : PParabolic.Space n × ℝ → ℝ := fun z => ∫ u, κ u * P (z.1,z.2-u)
    let H : PParabolic.Space n × ℝ → ℝ := fun z => ∫ u, κ u * F (z.1,z.2-u)
    Measurable F ∧ (∀ z, 0 ≤ F z ∧ F z ≤ a) ∧
    Measurable H ∧ (∀ z, 0 ≤ H z ∧ H z ≤ a) := by
  let F : PParabolic.Space n × ℝ → ℝ := fun z => ∫ u, κ u * P (z.1,z.2-u)
  let H : PParabolic.Space n × ℝ → ℝ := fun z => ∫ u, κ u * F (z.1,z.2-u)
  have hstep : ∀ (g : PParabolic.Space n × ℝ → ℝ), Measurable g →
      (∀ z, 0 ≤ g z ∧ g z ≤ a) →
      Measurable (fun z : PParabolic.Space n × ℝ => ∫ u, κ u * g (z.1,z.2-u)) ∧
      ∀ z : PParabolic.Space n × ℝ, 0 ≤ (∫ u, κ u * g (z.1,z.2-u)) ∧
        (∫ u, κ u * g (z.1,z.2-u)) ≤ a := by
    intro g hg hgb
    have hpair : Measurable (fun q : (PParabolic.Space n × ℝ) × ℝ =>
        κ q.2 * g (q.1.1,q.1.2-q.2)) := by
      exact (hk.comp measurable_snd).mul
        (hg.comp (measurable_fst.fst.prodMk (measurable_fst.snd.sub measurable_snd)))
    have hmeas : Measurable (fun z : PParabolic.Space n × ℝ => ∫ u, κ u * g (z.1,z.2-u)) :=
      hpair.stronglyMeasurable.integral_prod_right.measurable
    refine ⟨hmeas, ?_⟩
    intro z
    have hprod : Integrable (fun u => κ u * g (z.1,z.2-u)) := by
      apply (hκ.const_mul a).mono'
      · exact (hk.mul (hg.comp (measurable_const.prodMk (measurable_const.sub measurable_id)))).aestronglyMeasurable
      · filter_upwards with u
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hκnonneg u) (hgb _).1)]
        exact mul_le_mul_of_nonneg_left (hgb _).2 (hκnonneg u) |>.trans_eq (mul_comm _ _)
    have hlower : 0 ≤ ∫ u, κ u * g (z.1,z.2-u) :=
      integral_nonneg (fun u => mul_nonneg (hκnonneg u) (hgb _).1)
    have hupper := integral_mono_ae hprod (hκ.const_mul a)
      (Eventually.of_forall fun u => by
        have h := mul_le_mul_of_nonneg_left (hgb (z.1,z.2-u)).2 (hκnonneg u)
        simpa [mul_comm] using h)
    rw [integral_const_mul, hκmass, mul_one] at hupper
    exact ⟨hlower,hupper⟩
  obtain ⟨hF,hFb⟩ := hstep P hP hPbound
  obtain ⟨hH,hHb⟩ := hstep F hF hFb
  exact ⟨hF,hFb,hH,hHb⟩

/-- Double convolution of the actual potential is measurable, bounded, and
    integrable on any finite measure carried by the source compact set. -/
private theorem compactPotential_double_kernel_restricted_integrable
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) (μ : Measure (PParabolic.Capacity.continuation d))
    (hfinite : μ (Subtype.val ⁻¹' d.compactSet) ≠ ∞)
    (κ : ℝ → ℝ) (hk : Measurable κ) (hκ : Integrable κ)
    (hκnonneg : ∀ t, 0 ≤ κ t) (hκmass : ∫ t, κ t = 1) :
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    let F : PParabolic.Space n × ℝ → ℝ := fun z => ∫ u, κ u * P (z.1,z.2-u)
    let H : PParabolic.Space n × ℝ → ℝ := fun z => ∫ u, κ u * F (z.1,z.2-u)
    Measurable H ∧ (∀ z, 0 ≤ H z ∧ H z ≤ d.height) ∧
      Integrable (fun z : PParabolic.Capacity.continuation d => H z.val)
        (μ.restrict (Subtype.val ⁻¹' d.compactSet)) := by
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  let F : PParabolic.Space n × ℝ → ℝ := fun z => ∫ u, κ u * P (z.1,z.2-u)
  let H : PParabolic.Space n × ℝ → ℝ := fun z => ∫ u, κ u * F (z.1,z.2-u)
  obtain ⟨_hF,_hFbound,hH,hHbound⟩ := two_time_kernel_measurable_and_bounds P
    (PParabolic.Capacity.Internal.Necessity.compactPotential_global_real_measurable p d) d.height d.height_pos.le
    (PParabolic.Capacity.Internal.Necessity.compactPotential_global_real_bounds hn p hp d) κ hk hκ hκnonneg hκmass
  let : IsFiniteMeasure (μ.restrict (Subtype.val ⁻¹' d.compactSet)) :=
    isFiniteMeasure_restrict.mpr hfinite
  refine ⟨hH,hHbound,?_⟩
  apply Integrable.of_bound (hH.comp measurable_subtype_coe).aestronglyMeasurable d.height
  filter_upwards with z
  change ‖H z.val‖ ≤ d.height
  rw [Real.norm_eq_abs, abs_of_nonneg (hHbound z.val).1]
  exact (hHbound z.val).2

end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener
open scoped Topology ENNReal
open Wiener.Comparison Wiener.LocalEnergy.Weak
namespace Wiener.Necessity

private theorem symmetric_time_convolution_lower_measurable (κ f : ℝ → ℝ)
    (hκm : Measurable κ) (hκ : Integrable κ volume) (hκnonneg : ∀ u, 0 ≤ κ u)
    (hsym : ∀ u, κ (-u) = κ u) (hmass : ∫ u, κ u = 1)
    (h : ℝ) (_hh : 0 < h) (hks : Function.support κ ⊆ Ioo (-h) h)
    (s T A B : ℝ) (_hA : 0 ≤ A) (_hB : 0 ≤ B)
    (hf : Measurable f) (hfb : ∀ t, 0 ≤ f t ∧ f t ≤ B)
    (hcontact : ∀ t, s < t → t ≤ T → A ≤ f t) :
    let V : ℝ → ℝ := fun t => ∫ u, κ u * f (t-u)
    Measurable V ∧ (∀ t, 0 ≤ V t ∧ V t ≤ B) ∧
      ∀ t, s ≤ t → t ≤ T-h → A/2 ≤ V t := by
  classical
  dsimp only
  have hhalf := (PParabolic.Capacity.Internal.Necessity.symmetric_time_kernel_half_mass κ hκ hsym hmass).1
  let V : ℝ → ℝ := fun t => ∫ u, κ u * f (t-u)
  have hprod : Measurable (fun z : ℝ × ℝ => κ z.2 * f (z.1-z.2)) :=
    (hκm.comp measurable_snd).mul (hf.comp (measurable_fst.sub measurable_snd))
  have hVm : Measurable V := hprod.stronglyMeasurable.integral_prod_right.measurable
  have hint (t : ℝ) : Integrable (fun u => κ u * f (t-u)) volume := by
    have hfbound : ∀ᵐ u : ℝ ∂volume, ‖f (t-u)‖ ≤ B :=
      Filter.Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hfb _).1]
        exact (hfb _).2
    have hfmeas : AEStronglyMeasurable (fun u => f (t-u)) volume :=
      (hf.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    simpa only [mul_comm] using hκ.bdd_mul hfmeas hfbound
  have hVbounds (t : ℝ) : 0 ≤ V t ∧ V t ≤ B := by
    constructor
    · exact integral_nonneg fun u => mul_nonneg (hκnonneg u) (hfb _).1
    · calc
        V t ≤ ∫ u, κ u * B := integral_mono (hint t) (hκ.mul_const B)
          (fun u => mul_le_mul_of_nonneg_left (hfb _).2 (hκnonneg u))
        _ = B := by rw [integral_mul_const, hmass, one_mul]
  refine ⟨hVm,hVbounds,?_⟩
  intro t hst htT
  let lower : ℝ → ℝ := (Iio (0 : ℝ)).indicator (fun u => A * κ u)
  have hilower : Integrable lower volume := (hκ.const_mul A).indicator measurableSet_Iio
  have hle : ∀ u, lower u ≤ κ u * f (t-u) := by
    intro u
    by_cases hu : u < 0
    · have hu' : u ∈ Iio (0 : ℝ) := hu
      rw [show lower u = A * κ u from indicator_of_mem hu' (fun u => A * κ u)]
      by_cases hk : κ u = 0
      · simp only [hk, mul_zero, zero_mul, le_refl]
      · have hus := hks hk
        have hlow : s < t-u := by linarith
        have hhigh : t-u ≤ T := by linarith [hus.1]
        nlinarith [mul_nonneg (hκnonneg u) (sub_nonneg.mpr (hcontact (t-u) hlow hhigh))]
    · have hu' : u ∉ Iio (0 : ℝ) := hu
      rw [show lower u = 0 from indicator_of_notMem hu' (fun u => A * κ u)]
      exact mul_nonneg (hκnonneg u) (hfb _).1
  have hI : (∫ u, lower u) = A / 2 := by
    rw [show lower = (Iio (0 : ℝ)).indicator (fun u => A * κ u) from rfl,
      integral_indicator measurableSet_Iio, integral_const_mul, hhalf]
    ring
  calc
    A/2 = ∫ u, lower u := hI.symm
    _ ≤ V t := integral_mono hilower (hint t) hle


/-- Two symmetric time convolutions retain a quarter of a contact level,
including at the lower endpoint and up to two kernel radii before the top. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.symmetric_double_time_convolution_lower_measurable (κ f : ℝ → ℝ)
    (hκm : Measurable κ) (hκ : Integrable κ volume) (hκnonneg : ∀ u, 0 ≤ κ u)
    (hsym : ∀ u, κ (-u) = κ u) (hmass : ∫ u, κ u = 1)
    (h : ℝ) (hh : 0 < h) (hks : Function.support κ ⊆ Ioo (-h) h)
    (s T a : ℝ) (ha : 0 ≤ a) (hf : Measurable f)
    (hfb : ∀ t, 0 ≤ f t ∧ f t ≤ a)
    (hcontact : ∀ t, s < t → t ≤ T → a ≤ f t) :
    let V : ℝ → ℝ := fun t => ∫ u, κ u * f (t-u)
    let W : ℝ → ℝ := fun t => ∫ u, κ u * V (t-u)
    ∀ t, s ≤ t → t ≤ T-2*h → a/4 ≤ W t := by
  dsimp only
  let V : ℝ → ℝ := fun t => ∫ u, κ u * f (t-u)
  obtain ⟨hVm,hVb,hVlower⟩ := Wiener.Necessity.symmetric_time_convolution_lower_measurable κ f hκm hκ hκnonneg
    hsym hmass h hh hks s T a a ha ha hf hfb hcontact
  have hcontact' : ∀ t, s < t → t ≤ T-h → a/2 ≤ V t := by
    intro t ht hT
    exact hVlower t ht.le hT
  obtain ⟨_hWm,_hWb,hWlower⟩ := Wiener.Necessity.symmetric_time_convolution_lower_measurable κ V hκm hκ hκnonneg
    hsym hmass h hh hks s (T-h) (a/2) a (by linarith) ha hVm hVb hcontact'
  intro t hst htT
  have htop : t ≤ (T-h)-h := by linarith
  have h := hWlower t hst htop
  convert h using 1
  ring



/-- Height-mass estimate for the actual finite-union potential, under the displayed source energy estimate. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.finite_cube_union_height_mass_source
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) (N : ℕ) (x0 : Fin N → PParabolic.Space n)
    (r s T : Fin N → ℝ) (hr : ∀ j, 0 < r j) (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j)))
    (κ : ℝ → ℝ → ℝ)
    (hkmeas : ∀ h, 0 < h → Measurable (κ h))
    (hkint : ∀ h, 0 < h → Integrable (κ h))
    (hknonneg : ∀ h, 0 < h → ∀ u, 0 ≤ κ h u)
    (hkmass : ∀ h, 0 < h → ∫ u, κ h u = 1)
    (hkeven : ∀ h, 0 < h → ∀ u, κ h (-u) = κ h u)
    (hksupport : ∀ h, 0 < h → ∀ u, h ≤ |u| → κ h u = 0)
 :
    let U := PParabolic.Capacity.continuation d
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    let C : Fin N → Set (PParabolic.Space n) := fun j =>
      Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j))
    let K : Set U := Subtype.val ⁻¹' d.compactSet
    let H : ℝ → PParabolic.Space n × ℝ → ℝ := fun h z => ∫ u, κ h u * ∫ v, κ h v * P (z.1,z.2-u-v)
    ∃ μ : Measure U, IsLocallyFiniteMeasure μ ∧ μ.Regular ∧
      (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U P G ∧ ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val) (volume.restrict U) ∧
          (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val z) = ∫ z : U, φ.val z.val ∂μ) ∧
      (∀ ν : Measure U, IsLocallyFiniteMeasure ν → ν.Regular →
        (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U P G ∧ ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val) (volume.restrict U) ∧
            (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val z) = ∫ z : U, φ.val z.val ∂ν) → ν = μ) ∧
      μ K < ∞ ∧
      (∀ j, μ (Subtype.val ⁻¹' (C j ×ˢ ({T j} : Set ℝ))) = 0) ∧
      (∀ j, Tendsto (fun h : ℝ => μ (Subtype.val ⁻¹'
        (C j ×ˢ Icc (T j-2*h) (T j)))) (𝓝[>] (0:ℝ)) (𝓝 0)) ∧
      Tendsto (fun h : ℝ => μ (⋃ j : Fin N, Subtype.val ⁻¹'
        (C j ×ˢ Icc (T j-2*h) (T j)))) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      ∀ (E : ℝ) (err : ℝ → ℝ), Tendsto err (𝓝[>] (0:ℝ)) (𝓝 0) →
        (∀ᶠ h in 𝓝[>] (0:ℝ), (∫ z : U, H h z.val ∂μ.restrict K) ≤ E + err h) →
        (d.height/4) * μ.real K ≤
          Filter.liminf (fun h => ∫ z : U, H h z.val ∂μ.restrict K) (𝓝[>] (0:ℝ)) ∧
        Filter.liminf (fun h => ∫ z : U, H h z.val ∂μ.restrict K) (𝓝[>] (0:ℝ)) ≤ E ∧
        μ.real K ≤ (4/d.height) * E := by
  classical
  let U := PParabolic.Capacity.continuation d
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  let C : Fin N → Set (PParabolic.Space n) := fun j =>
    Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j))
  let K : Set U := Subtype.val ⁻¹' d.compactSet
  let H : ℝ → PParabolic.Space n × ℝ → ℝ := fun h z => ∫ u, κ h u * ∫ v, κ h v * P (z.1,z.2-u-v)
  obtain ⟨μ,hμloc,hμreg,hμrep,hμzero,hμfinite,hμuniq,hcols,hunion⟩ :=
    PParabolic.Capacity.Internal.Necessity.finite_cube_union_actual_terminal_collar hn p hp d N x0 r s T hr hst hK
  refine ⟨μ,hμloc,hμreg,hμrep,hμuniq,hμfinite,hμzero,hcols,hunion,?_⟩
  intro E err herr henergy
  have hKmeas : MeasurableSet K := d.isCompact.isClosed.measurableSet.preimage measurable_subtype_coe
  let X := K
  let ν : Measure X := Measure.comap (Subtype.val : X → U) μ
  let e : X → U := Subtype.val
  have he : MeasurableEmbedding e := MeasurableEmbedding.subtype_coe hKmeas
  have hrange : Set.range e = K := by ext z; simp [e,X]
  have hνuniv : ν Set.univ = μ K := by
    rw [he.comap_apply, Set.image_univ, hrange]
  let : IsFiniteMeasure ν := ⟨by rw [hνuniv]; exact hμfinite⟩
  have hmap : Measure.map e ν = μ.restrict K := by rw [he.map_comap,hrange]
  have hνreal : ν.real Set.univ = μ.real K := by simp only [Measure.real_def,hνuniv]
  let D : Fin N → Set X := fun j => {z | z.val.val.1 ∈ C j}
  let time : X → ℝ := fun z => z.val.val.2
  have htime : Measurable time := measurable_snd.comp (measurable_subtype_coe.comp measurable_subtype_coe)
  have hD : ∀ j, MeasurableSet (D j) := by
    intro j
    have hc : MeasurableSet (C j) := (isClosed_set_pi (fun i _ => isClosed_Icc)).measurableSet
    exact hc.preimage (measurable_fst.comp (measurable_subtype_coe.comp measurable_subtype_coe))
  have hcover : ∀ z : X, ∃ j, z ∈ D j ∧ time z ∈ Icc (s j) (T j) := by
    intro z
    have hz : z.val.val ∈ d.compactSet := z.property
    rw [hK] at hz
    obtain ⟨j,hj⟩ := mem_iUnion.mp hz
    exact ⟨j,hj.1,hj.2⟩
  have hzero : ∀ j, ν (D j ∩ time ⁻¹' ({T j} : Set ℝ)) = 0 := by
    intro j
    rw [he.comap_apply]
    apply le_antisymm _ bot_le
    apply le_trans (measure_mono ?_) (hμzero j).le
    rintro y ⟨z, hz, rfl⟩
    exact ⟨hz.1,hz.2⟩
  let f : ℝ → X → ℝ := fun h z => H h z.val.val
  have hf : ∀ h, 0 < h → Integrable (f h) ν := by
    intro h hh
    have h := (Wiener.Necessity.compactPotential_double_kernel_restricted_integrable hn p hp d μ hμfinite.ne
      (κ h) (hkmeas h hh) (hkint h hh) (hknonneg h hh) (hkmass h hh)).2.2
    rw [← hmap] at h
    exact he.integrable_map_iff.mp h
  have hbound : ∀ h, 0 < h → ∀ z, 0 ≤ f h z ∧ f h z ≤ d.height := by
    intro h hh z
    have h := (Wiener.Necessity.compactPotential_double_kernel_restricted_integrable hn p hp d μ hμfinite.ne
      (κ h) (hkmeas h hh) (hkint h hh) (hknonneg h hh) (hkmass h hh)).2.1 z.val.val
    exact h
  have hlower : ∀ h, 0 < h → ∀ j z, z ∈ D j → time z ∈ Icc (s j) (T j-2*h) →
      d.height/4 ≤ f h z := by
    intro h hh j z hz ht
    have hks : Function.support (κ h) ⊆ Ioo (-h) h := by
      intro u hu
      have habs : |u| < h := lt_of_not_ge (fun huv => hu (hksupport h hh u huv))
      exact abs_lt.mp habs
    have hcontactRaw := (PParabolic.Capacity.Internal.Necessity.finite_cube_union_potential_contact_terminal_mass hn p hp d N x0 r s T hr hst hK).2.2.1
    have hcontact : ∀ t, s j < t → t ≤ T j → d.height ≤ P (z.val.val.1,t) := by
      intro t hst' htT
      have he := hcontactRaw j (z.val.val.1,t) ⟨hz,hst',htT⟩
      simpa only [P, EReal.toReal_coe] using (le_of_eq (congrArg EReal.toReal he).symm)
    have hPmeas : Measurable (fun t : ℝ => P (z.val.val.1,t)) :=
      (PParabolic.Capacity.Internal.Necessity.compactPotential_global_real_measurable p d).comp (measurable_const.prodMk measurable_id)
    have hPb : ∀ t, 0 ≤ P (z.val.val.1,t) ∧ P (z.val.val.1,t) ≤ d.height :=
      fun t => PParabolic.Capacity.Internal.Necessity.compactPotential_global_real_bounds hn p hp d _
    have hc := PParabolic.Capacity.Internal.Necessity.symmetric_double_time_convolution_lower_measurable (κ h)
      (fun t => P (z.val.val.1,t)) (hkmeas h hh) (hkint h hh) (hknonneg h hh)
      (hkeven h hh) (hkmass h hh) h hh hks (s j) (T j) d.height d.height_pos.le
      hPmeas hPb hcontact (time z) ht.1 ht.2
    exact hc
  have hint (h : ℝ) : (∫ z : X, f h z ∂ν) = ∫ z : U, H h z.val ∂μ.restrict K := by
    have hi := he.integral_map (μ := ν) (fun z : U => H h z.val)
    rw [hmap] at hi
    exact hi.symm
  have henergy' : ∀ᶠ h in 𝓝[>] (0:ℝ), (∫ z : X, f h z ∂ν) ≤ E + err h := by
    filter_upwards [henergy] with h hh
    rwa [hint h]
  obtain ⟨_hc,hl,hu,hm⟩ := Wiener.Necessity.finite_slab_height_mass_abstract ν D hD time htime s T
    hcover hzero f d.height d.height E d.height_pos hf hbound hlower err herr henergy'
  have heq : (fun h => ∫ z : X, f h z ∂ν) =
      (fun h => ∫ z : U, H h z.val ∂μ.restrict K) := funext hint
  rw [heq,hνreal] at hl
  rw [heq] at hu
  rw [hνreal] at hm
  exact ⟨hl,hu,hm⟩
end Wiener.Necessity
end
