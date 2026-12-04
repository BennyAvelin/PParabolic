/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Continuity.HomogeneousRegularity.Predicate
public import PParabolic.Regularity.Continuity.HomogeneousRegularity.SingularIteration
public import PParabolic.Regularity.WeakConvergence.BoundedSupersolutionLimit
public import PParabolic.Regularity.Continuity.LocalSourceBounds
public import PParabolic.Regularity.Singular.GoodBottomComparisonSource
public import PParabolic.Equation.Weak.LocalSobolevCoherence
public import PParabolic.FunctionSpaces.TimeDependent.StandardAnalysis
public import PParabolic.Equation.Weak.PrimitiveDifference.Constant
public import Mathlib.Topology.Separation.Basic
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

private theorem integral_add_zero_local {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (f g : α → ℝ) (hg : Integrable g μ)
    (hzero : (∫ x, g x ∂μ) = 0) :
    (∫ x, f x + g x ∂μ) = ∫ x, f x ∂μ := by
  by_cases hf : Integrable f μ
  · rw [integral_add hf hg, hzero, add_zero]
  · rw [integral_undef ((integrable_add_iff_integrable_left' hg).not.mpr hf),
      integral_undef hf]

private theorem integral_const_mul_testTimeDerivative_open {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {φ : PParabolic.Analysis.smoothTestSubmodule U} (k : ℝ) :
    (∫ z, k * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z ∂volume.restrict U) = 0 := by
  have hglobalProd : (∫ z, k * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z
      ∂(volume : Measure (PParabolic.Space n)).prod volume) = 0 := by
    simpa only [Measure.restrict_univ] using
      PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.integral_const_mul_timeDerivative_eq_zero
        (φ.property.1.of_le (by simp)) φ.property.2.1 univ k
  have hglobal : (∫ z, k * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z ∂volume) = 0 := by
    rw [Measure.volume_eq_prod]
    exact hglobalProd
  have hrestrict : (∫ z, k * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z ∂volume.restrict U) =
      ∫ z, k * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z ∂volume := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    have hd := fderiv_of_notMem_tsupport ℝ (fun hm => hz (φ.property.2.2 hm))
    simp only [PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative, hd, zero_apply, mul_zero]
  rw [hrestrict]
  exact hglobal

private theorem integral_weakIntegrand_add_const_open {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (φ : PParabolic.Analysis.smoothTestSubmodule U) (k : ℝ) :
    (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun y => v y+k) G φ.val z ∂volume.restrict U) =
      ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ.val z ∂volume.restrict U := by
  have hprod : Integrable (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val)
      ((volume : Measure (PParabolic.Space n)).prod volume) := by
    simpa only [Measure.restrict_univ] using
      PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.integrable_timeDerivative
        (φ.property.1.of_le (by simp)) φ.property.2.1 univ
  have hglobal : Integrable (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val) volume := by
    rw [Measure.volume_eq_prod]
    exact hprod
  have hi : Integrable (fun z => (-k) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z)
      (volume.restrict U) :=
    (hglobal.mono_measure Measure.restrict_le_self).const_mul (-k)
  have heq : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun y => v y+k) G φ.val =ᵐ[volume.restrict U]
      fun z => PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ.val z + (-k) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z := by
    filter_upwards [] with z
    simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand]
    ring
  rw [integral_congr_ae heq]
  exact integral_add_zero_local _ _ hi
    (integral_const_mul_testTimeDerivative_open (φ := φ) (-k))

private theorem rawEnergy_add_const {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G) (k : ℝ) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U (fun z => u z+k) G := by
  refine ⟨h.1.add aestronglyMeasurable_const, h.2.1, ?_⟩
  intro D hD hDc a b hab hDU
  have hE := h.2.2 D hD hDc a b hab hDU
  exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.add_const_bounded (h := hE) (hDc.isBounded.subset subset_closure) k)

private theorem rawEnergy_restrict {n : ℕ} {p : PParabolic.Exponent}
    {U V : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G) (hVU : V ⊆ U) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p V u G := by
  refine ⟨h.1.mono_measure (Measure.restrict_mono hVU le_rfl),
    h.2.1.mono_measure (Measure.restrict_mono hVU le_rfl), ?_⟩
  intro D hD hDc a b hab hQV
  exact h.2.2 D hD hDc a b hab (fun z hz => hVU (hQV hz))

private theorem rawHomogeneous_add_const_supersolution {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn p U u G) (k : ℝ) :
    PParabolic.IsWeakSupersolutionWith p U (fun z => u z+k) G := by
  refine ⟨rawEnergy_add_const h.1 k, ?_⟩
  intro φ hφ
  calc
    0 ≤ ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => u z+k) G φ.val z ∂volume.restrict U := by
      rw [integral_weakIntegrand_add_const_open]
      exact le_of_eq ((h.2 φ).2.symm)

private theorem rawSupersolution_restrict {n : ℕ} {p : PParabolic.Exponent}
    {U V : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.IsWeakSupersolutionWith p U u G) (hVU : V ⊆ U) :
    PParabolic.IsWeakSupersolutionWith p V u G := by
  refine ⟨rawEnergy_restrict h.1 hVU, ?_⟩
  intro φ hφ
  let φU : PParabolic.Analysis.smoothTestSubmodule U :=
    ⟨φ.val, φ.property.1, φ.property.2.1, φ.property.2.2.trans hVU⟩
  have hpos := h.2 φU (fun z => hφ z)
  have heq : (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z ∂volume.restrict V) =
      ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φU.val z ∂volume.restrict U := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun z hz => PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u G φ.val
        (fun hs => hz (φ.property.2.2 hs))),
      setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun z hz => PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u G φU.val
        (fun hs => hz (φU.property.2.2 hs)))]
  rw [heq]
  exact hpos

private theorem exists_compact_open_neighborhood {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U) {K : Set (PParabolic.Space n × ℝ)}
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧ K ⊆ V ∧ IsCompact (closure V) ∧ closure V ⊆ U := by
  obtain ⟨W, hWo, hKW, hWc⟩ := exists_isOpen_superset_and_isCompact_closure hK
  obtain ⟨V₀, hV₀, hKV₀, hV₀U⟩ :=
    hK.exists_isOpen_closure_subset (hU.mem_nhdsSet.mpr hKU)
  let V := V₀ ∩ W
  have hVopen : IsOpen V := hV₀.inter hWo
  have hKV : K ⊆ V := fun z hz => ⟨hKV₀ hz, hKW hz⟩
  have hVsubV₀ : closure V ⊆ closure V₀ := closure_mono inter_subset_left
  have hVsubW : closure V ⊆ closure W := closure_mono inter_subset_right
  have hVsubU : closure V ⊆ U := hVsubV₀.trans hV₀U
  have hVcompact : IsCompact (closure V) := hWc.of_isClosed_subset isClosed_closure hVsubW
  exact ⟨V, hVopen, hKV, hVcompact, hVsubU⟩

private theorem cauchyInMeasure_of_tendstoInMeasure {α E : Type*}
    [MeasurableSpace α] [NormedAddCommGroup E] (μ : Measure α)
    (f : ℕ → α → E) (g : α → E)
    (hlim : TendstoInMeasure μ f atTop g) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun k : ℕ × ℕ => μ {z | ε ≤ ‖f k.1 z-f k.2 z‖}) atTop (𝓝 0) := by
  intro ε hε
  have hlimNorm : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun j : ℕ => μ {z | δ ≤ ‖f j z-g z‖}) atTop (𝓝 0) :=
    tendstoInMeasure_iff_norm.mp hlim
  have hhalf : Tendsto (fun j : ℕ => μ {z | ε/2 ≤ ‖f j z-g z‖}) atTop (𝓝 0) :=
    hlimNorm (ε/2) (by linarith)
  have hfst : Tendsto (fun k : ℕ × ℕ => k.1) atTop atTop := by
    rw [← Filter.prod_atTop_atTop_eq]
    exact Filter.tendsto_fst
  have hsnd : Tendsto (fun k : ℕ × ℕ => k.2) atTop atTop := by
    rw [← Filter.prod_atTop_atTop_eq]
    exact Filter.tendsto_snd
  have hsum := (hhalf.comp hfst).add (hhalf.comp hsnd)
  have hsubset (k : ℕ × ℕ) :
      {z | ε ≤ ‖f k.1 z-f k.2 z‖} ⊆
        {z | ε/2 ≤ ‖f k.1 z-g z‖} ∪ {z | ε/2 ≤ ‖f k.2 z-g z‖} := by
    intro z hz
    by_cases h₁ : ε/2 ≤ ‖f k.1 z-g z‖
    · exact Or.inl h₁
    by_cases h₂ : ε/2 ≤ ‖f k.2 z-g z‖
    · exact Or.inr h₂
    have htriangle : ‖f k.1 z-f k.2 z‖ ≤
        ‖f k.1 z-g z‖ + ‖f k.2 z-g z‖ := by
      have heq : f k.1 z-f k.2 z = (f k.1 z-g z)-(f k.2 z-g z) := by abel
      rw [heq]
      exact norm_sub_le _ _
    have hi : ‖f k.1 z-g z‖ < ε/2 := lt_of_not_ge h₁
    have hj : ‖f k.2 z-g z‖ < ε/2 := lt_of_not_ge h₂
    change ε ≤ ‖f k.1 z-f k.2 z‖ at hz
    linarith
  have hbound (k : ℕ × ℕ) :
      μ {z | ε ≤ ‖f k.1 z-f k.2 z‖} ≤
        μ {z | ε/2 ≤ ‖f k.1 z-g z‖} + μ {z | ε/2 ≤ ‖f k.2 z-g z‖} :=
    (measure_mono (hsubset k)).trans (measure_union_le _ _)
  have hsum' : Tendsto (fun k : ℕ × ℕ =>
      μ {z | ε/2 ≤ ‖f k.1 z-g z‖} + μ {z | ε/2 ≤ ‖f k.2 z-g z‖})
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_add] using hsum
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum'
    (fun _ => zero_le) hbound

private theorem local_bounded_limit_data {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (v : ℕ → PParabolic.Space n × ℝ → ℝ) (u : PParabolic.Space n × ℝ → ℝ)
    (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hv : ∀ j, PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn p U (v j) (G j))
    (hb : ∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
      ∃ M : ℝ, ∀ j, ∀ z ∈ E, |v j z| ≤ M)
    (hlim : ∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
      TendstoUniformlyOn v u atTop E)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ (V : Set (PParabolic.Space n × ℝ)) (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      IsOpen V ∧ K ⊆ V ∧ IsCompact (closure V) ∧ closure V ⊆ U ∧
      PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p V u H ∧
      (∀ j, MemLp (G j) p.q (volume.restrict K)) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ j,
        eLpNorm (G j) p.q (volume.restrict K) ≤ ENNReal.ofReal C) ∧
      MemLp u p.q (volume.restrict K) ∧
      Tendsto (fun j => eLpNorm (fun z => v j z-u z) p.q (volume.restrict K))
        atTop (𝓝 0) ∧
      TendstoInMeasure (volume.restrict K) G atTop H ∧
      Tendsto (fun j => eLpNorm
        (fun z => PParabolic.Equation.pFlux p (G j z)-PParabolic.Equation.pFlux p (H z)) 1 (volume.restrict K)) atTop (𝓝 0) ∧
      MemLp (fun z => PParabolic.Equation.pFlux p (H z)) (ENNReal.ofReal (p.val/(p.val-1)))
        (volume.restrict K) ∧
      (∀ j, MemLp (fun z => PParabolic.Equation.pFlux p (G j z))
        (ENNReal.ofReal (p.val/(p.val-1))) (volume.restrict K)) := by
  obtain ⟨V, hV, hKV, hVcompact, hVU⟩ := exists_compact_open_neighborhood hU hK hKU
  obtain ⟨M, hM⟩ := hb (closure V) hVcompact hVU
  let C : ℝ := max M 0 + 1
  have hCpos : 0 < C := by dsimp [C]; linarith [le_max_right M 0]
  have hMleC : M ≤ C := by dsimp [C]; linarith [le_max_left M 0]
  let w : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z => C+v j z
  have hsuperU (j : ℕ) : PParabolic.IsWeakSupersolutionWith p U (w j) (G j) := by
    simpa only [w, add_comm] using rawHomogeneous_add_const_supersolution (hv j) C
  have hsuperV (j : ℕ) : PParabolic.IsWeakSupersolutionWith p V (w j) (G j) :=
    rawSupersolution_restrict (hsuperU j) (subset_trans (fun z hz => subset_closure hz) hVU)
  have hbound (j : ℕ) :
      ∀ᵐ z ∂volume.restrict V, 0 ≤ w j z ∧ w j z ≤ 2*C := by
    apply (ae_restrict_iff' hV.measurableSet).2
    filter_upwards [] with z hzV
    have hvz := hM j z (subset_closure hzV)
    rw [abs_le] at hvz
    constructor
    · dsimp [w]
      linarith
    · dsimp [w]
      linarith
  have huniform : TendstoUniformlyOn v u atTop (closure V) := hlim (closure V) hVcompact hVU
  have hlimV : ∀ᵐ z ∂volume.restrict V,
      Tendsto (fun j => w j z) atTop (𝓝 (C+u z)) := by
    apply (ae_restrict_iff' hV.measurableSet).2
    filter_upwards [] with z hzV
    have hpoint := huniform.tendsto_at (subset_closure hzV)
    change Tendsto (fun j => C+v j z) atTop (𝓝 (C+u z))
    exact tendsto_const_nhds.add hpoint
  obtain ⟨H, hHsuper, hHcompact, _hHmeasure⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.bounded_supersolution_limit_source_general hn p V hV (2*C) w G (fun z => C+u z)
      hsuperV hbound hlimV
  have hKsubsetV : K ⊆ V := hKV
  have hKsubsetU : K ⊆ U := hKsubsetV.trans (subset_closure.trans hVU)
  have hdata := hHcompact K hK hKsubsetV
  rcases hdata with ⟨_hHmem, hGbound, hValues, _hGradientL1, _hSubseq,
    _hQuantitative, hGmeasure, _hFluxMeasure, hFluxL1, _hFluxBound,
    hFluxHMem, hFluxGMem, _hPairing⟩
  let μ := volume.restrict K
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have hGae (j : ℕ) : AEStronglyMeasurable (G j) μ :=
    ((hv j).1.2.1).mono_measure (Measure.restrict_mono hKsubsetU le_rfl)
  have hGmem (j : ℕ) : MemLp (G j) p.q μ := by
    obtain ⟨B, hB, hBg⟩ := hGbound
    exact ⟨hGae j, (hBg j).trans_lt ENNReal.ofReal_lt_top⟩
  have hvalueAes (j : ℕ) : AEStronglyMeasurable (v j) μ :=
    ((hv j).1.1).mono_measure (Measure.restrict_mono hKsubsetU le_rfl)
  have hvaluesBounds (j : ℕ) : ∀ᵐ z ∂μ, ‖v j z‖ ≤ C := by
    apply (ae_restrict_iff' hK.measurableSet).2
    filter_upwards [] with z hzK
    have habs := hM j z (subset_closure (hKV hzK))
    rw [Real.norm_eq_abs]
    exact habs.trans hMleC
  have hvalueMem (j : ℕ) : MemLp (v j) p.q μ := by
    have hconst : MemLp (fun _ : PParabolic.Space n × ℝ => C) p.q μ := memLp_const C
    exact hconst.mono' (hvalueAes j) (hvaluesBounds j)
  have hpointwise : ∀ᵐ z ∂μ, Tendsto (fun j => v j z) atTop (𝓝 (u z)) := by
    apply (ae_restrict_iff' hK.measurableSet).2
    filter_upwards [] with z hzK
    exact huniform.tendsto_at (subset_closure (hKV hzK))
  have huAes : AEStronglyMeasurable u μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun j => hvalueAes j) hpointwise
  have huBounds : ∀ᵐ z ∂μ, ‖u z‖ ≤ C := by
    apply (ae_restrict_iff' hK.measurableSet).2
    filter_upwards [] with z hzK
    have ht := huniform.tendsto_at (subset_closure (hKV hzK))
    have hvz (j : ℕ) : -C ≤ v j z ∧ v j z ≤ C := by
      have h := hM j z (subset_closure (hKV hzK))
      rw [abs_le] at h
      exact ⟨by linarith, by linarith⟩
    have huLower : -C ≤ u z := ge_of_tendsto ht (Eventually.of_forall fun j => (hvz j).1)
    have huUpper : u z ≤ C := le_of_tendsto ht (Eventually.of_forall fun j => (hvz j).2)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨huLower, huUpper⟩
  have huMem : MemLp u p.q μ := by
    have hconst : MemLp (fun _ : PParabolic.Space n × ℝ => C) p.q μ := memLp_const C
    exact hconst.mono' huAes huBounds
  have hvalueQ : Tendsto (fun j => eLpNorm (fun z => v j z-u z) p.q μ)
      atTop (𝓝 0) := by
    apply hValues.congr'
    filter_upwards [] with j
    apply eLpNorm_congr_ae
    filter_upwards [] with z
    change (C + v j z) - (C + u z) = v j z - u z
    ring
  refine ⟨V, H, hV, hKV, hVcompact, hVU, ?_, fun j => hGmem j,
    hGbound, huMem, hvalueQ, hGmeasure, hFluxL1, hFluxHMem, hFluxGMem⟩
  convert rawEnergy_add_const hHsuper.1 (-C) using 1
  ext z
  ring

/-- Stability of the literal homogeneous weak equation under local uniform
convergence and the corresponding flux convergence. -/
theorem _root_.PParabolic.Regularity.Internal.Legacy.LocalEnergy.Weak.homogeneous_locally_uniform_limit_general {n : ℕ} (_hn : 1 ≤ n) (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (_hU : IsOpen U)
    (v : ℕ → PParabolic.Space n × ℝ → ℝ) (u : PParabolic.Space n × ℝ → ℝ)
    (_hv : ∀ j, PParabolic.IsPParabolic p U (v j))
    (_hb : ∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
      ∃ M : ℝ, ∀ j, ∀ z ∈ E, |v j z| ≤ M)
    (_hlim : ∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
      TendstoUniformlyOn v u atTop E) :
    PParabolic.IsPParabolic p U u ∧
    ∃ (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      (∀ j, PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn p U (v j) (G j)) ∧ PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn p U u H ∧
      ∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
        Tendsto (fun j => eLpNorm (fun z => PParabolic.Equation.pFlux p (G j z)-PParabolic.Equation.pFlux p (H z)) 1
          (volume.restrict E)) atTop (𝓝 0) := by
  classical
  have hrawExists (j : ℕ) : ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn p U (v j) G :=
    PParabolic.IsWeakSolution.Internal.exists_raw_homogeneous p U _hU (v j) (_hv j).2
  choose G hG using hrawExists
  have hLocalData (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K) (hKU : K ⊆ U) :=
    Wiener.LocalEnergy.Weak.local_bounded_limit_data _hn p U _hU v u G hG _hb _hlim K hK hKU
  have hGradientBound (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K) (hKU : K ⊆ U) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ j, MemLp (G j) p.q (volume.restrict K) ∧
        eLpNorm (G j) p.q (volume.restrict K) ≤ ENNReal.ofReal C := by
    obtain ⟨_, _, _, _, _, _, _, hGmem, hGbound, _, _, _, _, _, _hfluxGmem⟩ :=
      hLocalData K hK hKU
    obtain ⟨C, hC, hnorm⟩ := hGbound
    exact ⟨C, hC, fun j => ⟨hGmem j, hnorm j⟩⟩
  have hGradientCauchy (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K) (hKU : K ⊆ U) :
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun k : ℕ × ℕ => (volume.restrict K)
          {z | ε ≤ ‖G k.1 z-G k.2 z‖}) atTop (𝓝 0) := by
    obtain ⟨_, H, _, _, _, _, _, _, _, _, _, hGmeasure, _, _, _hfluxGmem⟩ :=
      hLocalData K hK hKU
    exact Wiener.LocalEnergy.Weak.cauchyInMeasure_of_tendstoInMeasure (volume.restrict K) G H hGmeasure
  obtain ⟨H, hHm, hGlobal⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_global_limit_of_compact_cauchy p U _hU G hGradientBound hGradientCauchy
  have hPointwise (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
      Tendsto (fun j => v j z) atTop (𝓝 (u z)) := by
    have h := _hlim {z} isCompact_singleton (Set.singleton_subset_iff.mpr hz)
    exact h.tendsto_at (Set.mem_singleton z)
  have huAes : AEStronglyMeasurable u (volume.restrict U) := by
    apply aestronglyMeasurable_of_tendsto_ae atTop
      (fun j => (hG j).1.1)
    apply (ae_restrict_iff' _hU.measurableSet).2
    filter_upwards [] with z hz
    exact hPointwise z hz
  have hRawEnergy : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u H := by
    refine ⟨huAes, hHm, ?_⟩
    intro D hD hDc a b hab hDU
    let K := closure D ×ˢ Icc a b
    have hK : IsCompact K := hDc.prod isCompact_Icc
    have hKsub : K ⊆ U := hDU
    have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b ≤ volume.restrict K := by
      rw [show PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b = volume.restrict (PParabolic.spaceTimeCylinder D a b) from
        Measure.prod_restrict D (Ioo a b)]
      apply Measure.restrict_mono _ le_rfl
      intro z hz
      exact ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, hUmem, hvalueLimit, _, _, _, _hfluxGmem⟩ :=
      hLocalData K hK hKsub
    have hglobalK := hGlobal K hK hKsub
    have hvLimit : Tendsto (fun j => eLpNorm (fun z => v j z-u z)
        p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        hvalueLimit (fun _ => zero_le)
      intro j
      exact eLpNorm_mono_measure _ hmeasure
    exact PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.of_valueLp_gradientL1_limit p D
      (hDc.isBounded.subset subset_closure) a b v G u H
      (fun j => (hG j).1.2.2 D hD hDc a b hab hDU)
      (hUmem.mono_measure hmeasure)
      (hglobalK.1.mono_measure hmeasure) hvLimit
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hglobalK.2.1
        (fun _ => zero_le) (fun j => eLpNorm_mono_measure _ hmeasure))
  have huContinuous : ContinuousOn u U := by
    apply _hU.continuousOn_iff.mpr
    intro z hz
    obtain ⟨V, hV, hzV, hVcompact, hVU⟩ :=
      Wiener.LocalEnergy.Weak.exists_compact_open_neighborhood _hU isCompact_singleton
        (Set.singleton_subset_iff.mpr hz)
    have hUniform := _hlim (closure V) hVcompact hVU
    have hcontinuous (j : ℕ) : ContinuousOn (v j) (closure V) :=
      (_hv j).1.mono hVU
    have hlimitContinuous : ContinuousOn u (closure V) :=
      hUniform.continuousOn (Filter.Frequently.of_forall hcontinuous)
    exact hlimitContinuous.continuousAt
      (Filter.mem_of_superset (hV.mem_nhds (hzV (Set.mem_singleton z))) subset_closure)
  have htestLimit (φ : PParabolic.Analysis.smoothTestSubmodule U) :
      Tendsto (fun j => ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (v j) (G j) φ.val z
        ∂volume.restrict U) atTop
        (𝓝 (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ.val z ∂volume.restrict U)) := by
    let K := tsupport φ.val
    have hK : IsCompact K := φ.property.2.1
    have hKU : K ⊆ U := φ.property.2.2
    let μ := volume.restrict K
    let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
    obtain ⟨_, Hlocal, _, _, _, _, _, _, _, hUmem, hvalueLimit, hGmeasure,
      hfluxLocal, hfluxHlocal, _hfluxGmem⟩ := hLocalData K hK hKU
    have hglobalK := hGlobal K hK hKU
    have hGunique : Hlocal =ᵐ[μ] H := tendstoInMeasure_ae_unique hGmeasure hglobalK.2.2
    have hfluxLimit : Tendsto (fun j => eLpNorm
        (fun z => PParabolic.Equation.pFlux p (G j z)-PParabolic.Equation.pFlux p (H z)) 1 μ) atTop (𝓝 0) := by
      apply hfluxLocal.congr'
      filter_upwards [] with j
      apply eLpNorm_congr_ae
      filter_upwards [hGunique] with z hz
      rw [hz]
    have hvi (j : ℕ) : MemLp (v j) p.q μ :=
      ((hG j).1.memLp_compact _hU hK hKU).1
    have hui : MemLp u p.q μ := hUmem
    let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
    have hdt : MemLp (fun z => -PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z) p.dual.q μ := by
      exact ((((φ.property.1.of_le (by simp) : ContDiff ℝ 1 φ.val).continuous_fderiv
        (by norm_num)).clm_apply continuous_const).memLp_of_hasCompactSupport
          (φ.property.2.1.fderiv_apply ℝ (0,1))).neg.restrict K
    have hvaluePair := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_integral_mul_fixed hdt hui hvi hvalueLimit
    have hgradTest : MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val) ∞ μ :=
      (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.memLp_testSpatialGradient_C1
        (φ.property.1.of_le (by simp)) φ.property.2.1 ∞ volume).restrict K
    have hgradj (j : ℕ) : MemLp (G j) p.q μ :=
      ((hG j).1.memLp_compact _hU hK hKU).2
    have hfluxj (j : ℕ) : MemLp (fun z => PParabolic.Equation.pFlux p (G j z)) p.dual.q μ :=
      PParabolic.Equation.Internal.memLp_pFlux p (hgradj j)
    have hfluxH : MemLp (fun z => PParabolic.Equation.pFlux p (H z)) p.dual.q μ :=
      PParabolic.Equation.Internal.memLp_pFlux p hglobalK.1
    obtain ⟨hFi, hFint, hFluxPair⟩ :=
      PParabolic.Regularity.Internal.LocalEnergy.Weak.tendsto_integral_inner_of_eLpNorm_one_sub μ
        (fun j z => PParabolic.Equation.pFlux p (G j z)) (fun z => PParabolic.Equation.pFlux p (H z))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val)
        (fun j => (hfluxj j).integrable p.dual.q_one_lt.le)
        (hfluxH.integrable p.dual.q_one_lt.le) hgradTest hfluxLimit
    have hsum := hvaluePair.add hFluxPair
    have heq (w : PParabolic.Space n × ℝ → ℝ) (J : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) :
        (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w J φ.val z ∂volume.restrict U) =
          ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w J φ.val z ∂μ := by
      have hz (z : PParabolic.Space n × ℝ) (hz : z ∉ K) :
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w J φ.val z = 0 :=
        PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p w J φ.val hz
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun z hzU => hz z (fun hzK => hzU (hKU hzK))),
        setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    have hsumeq (w : PParabolic.Space n × ℝ → ℝ) (J : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
        (hT : Integrable (fun z => -PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z*w z) μ)
        (hX : Integrable (fun z => inner ℝ (PParabolic.Equation.pFlux p (J z))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) μ) :
        (∫ z, -PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z*w z ∂μ) +
          (∫ z, inner ℝ (PParabolic.Equation.pFlux p (J z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z) ∂μ) =
            ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w J φ.val z ∂μ := by
      rw [← integral_add hT hX]
      apply integral_congr_ae
      filter_upwards [] with z
      dsimp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand]
      ring
    have hiT (j : ℕ) : Integrable
        (fun z => -PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z * v j z) μ := hdt.integrable_mul (hvi j)
    have hiTu : Integrable
        (fun z => -PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z * u z) μ := hdt.integrable_mul hui
    have hsum' : Tendsto (fun j => ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (v j) (G j) φ.val z
        ∂volume.restrict U) atTop
        (𝓝 (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ.val z ∂volume.restrict U)) := by
      simpa only [hsumeq (v _) (G _) (hiT _) (hFi _),
        hsumeq u H hiTu hFint, heq] using hsum
    exact hsum'
  have hRawLimit : PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn p U u H := by
    refine ⟨hRawEnergy, ?_⟩
    intro φ
    refine ⟨hRawEnergy.integrable_weakIntegrand _hU φ, ?_⟩
    have hseq (j : ℕ) :
        (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (v j) (G j) φ.val z ∂volume.restrict U) = 0 :=
      (hG j).2 φ |>.2
    have hseq' : (fun j : ℕ =>
        ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (v j) (G j) φ.val z ∂volume.restrict U) =
          fun _ => (0 : ℝ) := funext hseq
    have hconstant := htestLimit φ
    rw [hseq'] at hconstant
    exact (tendsto_nhds_unique tendsto_const_nhds hconstant).symm
  obtain ⟨J, hJmeas, hJenergy, _hJpairing, hUnique⟩ :=
    PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p _hU u
      hRawEnergy.localBochnerSobolev
  have hJH := hUnique H hHm hRawEnergy.coherent.2
  have hWeakLimit : PParabolic.IsWeakSolution p U u := by
    refine ⟨hRawEnergy.localBochnerSobolev, J, ⟨hJmeas, ?_⟩, ?_⟩
    · intro D hD a b hab hDc hDU
      exact (hJenergy D hD a b hab hDc hDU).1
    · intro φ
      have hpair := hJH.2 φ φ.property.1 φ.property.2.1 φ.property.2.2
      exact hpair.2.2.trans ((hRawLimit.2 φ).2)
  have hPLimit : PParabolic.IsPParabolic p U u := ⟨huContinuous, hWeakLimit⟩
  refine ⟨hPLimit, G, H, hG, hRawLimit, ?_⟩
  · intro E hE hEU
    obtain ⟨_, Hlocal, _, _, _, _, _, _, _, _, _, hGmeasure, hfluxLocal,
      _hfluxHmem, _hfluxGmem⟩ :=
      hLocalData E hE hEU
    let μ := volume.restrict E
    let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hE.measure_lt_top.ne
    have hglobalE := hGlobal E hE hEU
    have hGunique : Hlocal =ᵐ[μ] H := by
      exact tendstoInMeasure_ae_unique hGmeasure hglobalE.2.2
    apply hfluxLocal.congr'
    filter_upwards [] with j
    apply eLpNorm_congr_ae
    filter_upwards [hGunique] with z hz
    rw [hz]

/-- The `2 ≤ n` form of `homogeneous_locally_uniform_limit_general`. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.homogeneous_locally_uniform_limit {n : ℕ} (_hn : 2 ≤ n) (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (_hU : IsOpen U)
    (v : ℕ → PParabolic.Space n × ℝ → ℝ) (u : PParabolic.Space n × ℝ → ℝ)
    (_hv : ∀ j, PParabolic.IsPParabolic p U (v j))
    (_hb : ∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
      ∃ M : ℝ, ∀ j, ∀ z ∈ E, |v j z| ≤ M)
    (_hlim : ∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
      TendstoUniformlyOn v u atTop E) :
    PParabolic.IsPParabolic p U u ∧
    ∃ (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      (∀ j, PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn p U (v j) (G j)) ∧ PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn p U u H ∧
      ∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
        Tendsto (fun j => eLpNorm (fun z => PParabolic.Equation.pFlux p (G j z)-PParabolic.Equation.pFlux p (H z)) 1
          (volume.restrict E)) atTop (𝓝 0) :=
  PParabolic.Regularity.Internal.Legacy.LocalEnergy.Weak.homogeneous_locally_uniform_limit_general (by omega) p U _hU v u _hv _hb _hlim

end Wiener.LocalEnergy.Weak
