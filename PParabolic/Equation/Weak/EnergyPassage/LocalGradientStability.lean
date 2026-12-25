/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Equation.Weak.Basic.MeasureAdapters
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.Equation.Weak.RawOpen
import PParabolic.Regularity.API.BoundedSupersolutionLimits
import PParabolic.Equation.Weak.WeakTruncation
import PParabolic.Equation.Weak.TruncatedEnergy
import PParabolic.Equation.Weak.PrimitiveDifference.Constant
import PParabolic.Equation.Weak.Affine.OpenDomainAddConstant
import PParabolic.Regularity.Moser.Cutoff.Measures
import Mathlib.Topology.MetricSpace.Thickening

/-! Local energy profile measurability, zero-level gradients, and stability of
coherent gradients under compact-local convergence.-/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace PParabolic.Equation.Internal

/-- Almost-everywhere strong measurability on the forward ray restricts to each finite
time interval.
-/
theorem aestronglyMeasurable_on_time_of_aestronglyMeasurable_on_ray {n : ℕ} {b T : ℝ}
    {E : Type*} [MeasurableSpace E] [TopologicalSpace E]
    (D : Set (PParabolic.Space n)) (u : PParabolic.Space n × ℝ → E)
    (hu : AEStronglyMeasurable u (volume.restrict (D ×ˢ Ioi b))) :
    AEStronglyMeasurable
      (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
        u (y.1, y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
  have hQ : PParabolic.spaceTimeCylinder D b T ⊆ D ×ˢ Ioi b := by
    intro y hy
    exact ⟨hy.1, hy.2.1⟩
  have huQ : AEStronglyMeasurable u
      (volume.restrict (PParabolic.spaceTimeCylinder D b T)) :=
    hu.mono_measure (Measure.restrict_mono hQ le_rfl)
  apply (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime
    (n := n) b T).aestronglyMeasurable_map_iff.mp
  rw [PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure,
    PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict,
    ← Measure.volume_eq_prod]
  exact huQ


end PParabolic.Equation.Internal

namespace PParabolic.Equation.LocalEnergy.Weak

/-- (arXiv:2610.26466v1, `subsec:capacity-foundations`) (manuscript, `lem:penalty`): A coherent
local Sobolev gradient vanishes almost everywhere on every scalar level of its
value. The result is globalized from compact cylinders by a countable cover of
the open set.
-/
theorem ae_coherent_gradient_eq_zero_on_level {n : ℕ} {p : Exponent}
    {U : Set (Space n × ℝ)} (hU : IsOpen U)
    {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hcoh : Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G)
    (c : ℝ) :
    ∀ᵐ z ∂volume.restrict U, u z = c → G z = 0 := by
  classical
  choose D a b hD hc hab hQ hys using fun z : U =>
    Equation.Internal.LocalEnergy.Weak.exists_point_interior_cylinder hU z
  let C (z : U) := spaceTimeCylinder (D z) (a z) (b z)
  have hCo (z : U) : IsOpen (C z) := (hD z).prod isOpen_Ioo
  have hwhole : U ⊆ ⋃ z : U, C z := by
    intro y hyU
    exact mem_iUnion.mpr ⟨⟨y, hyU⟩, hys ⟨y, hyU⟩⟩
  obtain ⟨s, hs, hsub⟩ :=
    (HereditarilyLindelofSpace.isLindelof U).elim_countable_subcover C hCo hwhole
  let I := s
  let : Countable I := hs.to_subtype
  have hcover : U = ⋃ i : I, C i.val := by
    apply subset_antisymm
    · intro y hy
      obtain ⟨z, hz⟩ := mem_iUnion.mp (hsub hy)
      obtain ⟨hzs, hyz⟩ := mem_iUnion.mp hz
      exact mem_iUnion.mpr ⟨⟨z, hzs⟩, hyz⟩
    · refine iUnion_subset fun i z hz => ?_
      exact hQ i.val ⟨subset_closure hz.1, ⟨hz.2.1.le, hz.2.2.le⟩⟩
  rw [hcover, ae_restrict_iUnion_iff]
  intro i
  have hcl : closure (spaceTimeCylinder (D i.val) (a i.val) (b i.val)) =
      closure (D i.val) ×ˢ Icc (a i.val) (b i.val) := by
    rw [spaceTimeCylinder, closure_prod_eq, closure_Ioo (hab i.val).ne]
  have hcompact : IsCompact
      (closure (spaceTimeCylinder (D i.val) (a i.val) (b i.val))) := by
    rw [hcl]
    exact (hc i.val).prod isCompact_Icc
  have hE := hcoh.2 (D i.val) (hD i.val) (a i.val) (b i.val)
    (hab i.val) hcompact (hcl ▸ hQ i.val)
  have hz := Equation.LocalEnergy.Weak.HasEnergyOn.Internal.gradient_zero_on_level
    (hE := hE) (hD i.val) ((hc i.val).isBounded.subset subset_closure) c
  rw [PParabolic.Regularity.LocalEnergy.Moser.cylinderMeasure_eq_volume_restrict] at hz
  exact hz


private theorem local_integral_add_zero {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (f g : α → ℝ) (hg : Integrable g μ)
    (hzero : (∫ x, g x ∂μ) = 0) :
    (∫ x, f x + g x ∂μ) = ∫ x, f x ∂μ := by
  by_cases hf : Integrable f μ
  · rw [integral_add hf hg, hzero, add_zero]
  · rw [integral_undef ((integrable_add_iff_integrable_left' hg).not.mpr hf), integral_undef hf]

private theorem local_timeDerivative_integral_zero {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)}
    (φ : PParabolic.Analysis.smoothTestSubmodule U) (k : ℝ) :
    (∫ z, k * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z
      ∂volume.restrict U) = 0 := by
  have hprod : Integrable (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val)
      ((volume : Measure (PParabolic.Space n)).prod volume) := by
    simpa only [Measure.restrict_univ] using
      PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.integrable_timeDerivative
        (φ.property.1.of_le (by simp)) φ.property.2.1 univ
  have hglobal : Integrable (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val) volume := by
    rw [Measure.volume_eq_prod]
    exact hprod
  have hzero : (∫ z, k * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z
      ∂volume) = 0 := by
    rw [Measure.volume_eq_prod]
    simpa only [Measure.restrict_univ] using
      PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.integral_const_mul_timeDerivative_eq_zero
        (φ.property.1.of_le (by simp)) φ.property.2.1 univ k
  have hrestrict : (∫ z, k * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z
      ∂volume.restrict U) =
      ∫ z, k * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z ∂volume := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    have hd := fderiv_of_notMem_tsupport ℝ (fun hm => hz (φ.property.2.2 hm))
    simp only [PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative, hd, zero_apply, mul_zero]
  rw [hrestrict]
  exact hzero

private theorem local_weakIntegrand_add_const {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} (u : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (φ : PParabolic.Analysis.smoothTestSubmodule U) (c : ℝ) :
    (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
        (fun z => u z + c) G φ.val z ∂volume.restrict U) =
      ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z
        ∂volume.restrict U := by
  have hglobal : Integrable (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val) volume := by
    rw [Measure.volume_eq_prod]
    simpa only [Measure.restrict_univ] using
      PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.integrable_timeDerivative
        (φ.property.1.of_le (by simp)) φ.property.2.1 univ
  have htime : Integrable
      (fun z => (-c) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z)
      (volume.restrict U) :=
    (hglobal.mono_measure Measure.restrict_le_self).const_mul (-c)
  have hEq : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => u z + c) G φ.val =ᵐ[volume.restrict U]
      fun z => PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z +
        (-c) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z := by
    filter_upwards [] with z
    simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand]
    ring
  rw [integral_congr_ae hEq]
  exact local_integral_add_zero _ _ htime
    (local_timeDerivative_integral_zero φ (-c))


private theorem weak_add_const {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.IsWeakSupersolutionWith p U u G) (c : ℝ) :
    PParabolic.IsWeakSupersolutionWith p U (fun z => u z + c) G := by
  refine ⟨PParabolic.Equation.LocalEnergy.Weak.raw_energy_add_const_open h.1 c, ?_⟩
  intro φ hφ
  rw [local_weakIntegrand_add_const]
  exact h.2 φ hφ

private theorem compact_open_neighborhood {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ V C : Set (PParabolic.Space n × ℝ), IsOpen V ∧ K ⊆ V ∧
      IsCompact C ∧ V ⊆ C ∧ C ⊆ U := by
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  let V := Metric.thickening δ K
  let C := Metric.cthickening δ K
  have hVK : K ⊆ V := Metric.self_subset_thickening hδ K
  have hVC : V ⊆ C := Metric.thickening_subset_cthickening δ K
  have hCU : C ⊆ U := hδU
  have hC : IsCompact C := by
    dsimp [C]
    exact hK.cthickening
  exact ⟨V, C, Metric.isOpen_thickening, hVK, hC, hVC, hCU⟩

/-- (arXiv:2610.26466v1, `subsec:capacity-foundations`) (manuscript, `lem:penalty`): For one
precompact open neighborhood, the local bounded-limit argument retains the actual
common lower and upper bounds on that neighborhood.
-/
private theorem local_gradient_stability_on_bounded_open
    {n : ℕ} (_hn : 2 ≤ n) (p : PParabolic.Exponent) (_hp : PParabolic.IsWienerExponent n p)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (v : ℕ → PParabolic.Space n × ℝ → ℝ)
    (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (u : PParabolic.Space n × ℝ → ℝ) (lower upper : ℝ)
    (hweak : ∀ j, PParabolic.IsWeakSupersolutionWith p U (v j) (G j))
    (hbound : ∀ j, ∀ᵐ z ∂volume.restrict U, lower ≤ v j z ∧ v j z ≤ upper)
    (hlim : ∀ᵐ z ∂volume.restrict U,
      Tendsto (fun j => v j z) atTop (𝓝 (u z))) :
    ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.IsWeakSupersolutionWith p U u H ∧
      ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ U →
        MemLp H p.q (volume.restrict K) ∧
        (∃ C : ℝ, 0 ≤ C ∧ ∀ j,
          eLpNorm (G j) p.q (volume.restrict K) ≤ ENNReal.ofReal C) ∧
        Tendsto (fun j => eLpNorm (fun z => v j z-u z) p.q (volume.restrict K))
          atTop (𝓝 0) ∧
        Tendsto (fun j => eLpNorm (fun z => G j z-H z) 1 (volume.restrict K))
          atTop (𝓝 0) ∧
        (∃ σ : ℕ → ℕ, StrictMono σ ∧
          ∀ᵐ z ∂volume.restrict K, Tendsto (fun j => G (σ j) z) atTop (𝓝 (H z))) ∧
        TendstoInMeasure (volume.restrict K) G atTop H ∧
        TendstoInMeasure (volume.restrict K)
          (fun j z => PParabolic.Equation.pFlux p (G j z)) atTop
          (fun z => PParabolic.Equation.pFlux p (H z)) ∧
        Tendsto (fun j => eLpNorm
          (fun z => PParabolic.Equation.pFlux p (G j z)-PParabolic.Equation.pFlux p (H z))
          1 (volume.restrict K)) atTop (𝓝 0) ∧
        (∀ V : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          MemLp V p.q (volume.restrict K) →
          (∀ j, Integrable (fun z => inner ℝ (PParabolic.Equation.pFlux p (G j z)) (V z))
              (volume.restrict K)) ∧
          Integrable (fun z => inner ℝ (PParabolic.Equation.pFlux p (H z)) (V z))
            (volume.restrict K) ∧
          Tendsto (fun j => ∫ z in K,
            inner ℝ (PParabolic.Equation.pFlux p (G j z)) (V z)) atTop
            (𝓝 (∫ z in K,
              inner ℝ (PParabolic.Equation.pFlux p (H z)) (V z)))) := by
  let v' : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z => v j z + (-lower)
  let u' : PParabolic.Space n × ℝ → ℝ := fun z => u z + (-lower)
  have hweak' (j : ℕ) : PParabolic.IsWeakSupersolutionWith p U (v' j) (G j) := by
    exact weak_add_const (hweak j) (-lower)
  have hbound' (j : ℕ) : ∀ᵐ z ∂volume.restrict U, 0 ≤ v' j z ∧ v' j z ≤ upper-lower := by
    filter_upwards [hbound j] with z hz
    dsimp [v']
    constructor <;> linarith
  have hlim' : ∀ᵐ z ∂volume.restrict U,
      Tendsto (fun j => v' j z) atTop (𝓝 (u' z)) := by
    filter_upwards [hlim] with z hz
    simpa only [v', u', sub_eq_add_neg] using hz.sub_const lower
  obtain ⟨H, hweak', hcompact, _⟩ :=
    PParabolic.IsWeakSupersolutionWith.of_tendsto_ae_bounded
      (by omega : 1 ≤ n) p U hU (upper-lower) v' G u' hweak' hbound' hlim'
  have hweakU : PParabolic.IsWeakSupersolutionWith p U u H := by
    have h := weak_add_const hweak' lower
    simpa [u'] using h
  refine ⟨H, hweakU, ?_⟩
  intro K hK hKU
  obtain ⟨hH, hGb, _, hgradL1, hsubseq, _, hGmeasure, hfluxMeasure, hfluxL1, _, _, _, hpair⟩ :=
    hcompact K hK hKU
  refine ⟨hH, hGb, ?_, hgradL1, hsubseq, hGmeasure, hfluxMeasure, hfluxL1, hpair⟩
  have hvalue := (hcompact K hK hKU).2.2.1
  have hvalueEq :
      (fun j => eLpNorm (fun z => v' j z-u' z) p.q (volume.restrict K)) =
        (fun j => eLpNorm (fun z => v j z-u z) p.q (volume.restrict K)) := by
    funext j
    congr 1
    funext z
    dsimp [v', u']
    ring
  rw [← hvalueEq]
  exact hvalue

private theorem local_compact_limit {n : ℕ} {p : PParabolic.Exponent}
    (hn : 2 ≤ n) (hp : PParabolic.IsWienerExponent n p)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (v : ℕ → PParabolic.Space n × ℝ → ℝ)
    (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hweak : ∀ j, PParabolic.IsWeakSupersolutionWith p U (v j) (G j))
    (hbound : ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ U →
      ∃ lower upper : ℝ, ∀ j, ∀ᵐ z ∂volume.restrict K,
        lower ≤ v j z ∧ v j z ≤ upper)
    (hlim : ∀ᵐ z ∂volume.restrict U,
      Tendsto (fun j => v j z) atTop (𝓝 (u z)))
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ V C : Set (PParabolic.Space n × ℝ),
      IsOpen V ∧ K ⊆ V ∧ IsCompact C ∧ V ⊆ C ∧ C ⊆ U ∧
      ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.IsWeakSupersolutionWith p V u H ∧
      MemLp H p.q (volume.restrict K) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ j,
        eLpNorm (G j) p.q (volume.restrict K) ≤ ENNReal.ofReal C) ∧
      Tendsto (fun j => eLpNorm (fun z => v j z-u z) p.q (volume.restrict K)) atTop (𝓝 0) ∧
      Tendsto (fun j => eLpNorm (fun z => G j z-H z) 1 (volume.restrict K)) atTop (𝓝 0) ∧
      (∃ σ : ℕ → ℕ, StrictMono σ ∧
        ∀ᵐ z ∂volume.restrict K, Tendsto (fun j => G (σ j) z) atTop (𝓝 (H z))) ∧
      TendstoInMeasure (volume.restrict K) G atTop H ∧
      TendstoInMeasure (volume.restrict K)
        (fun j z => PParabolic.Equation.pFlux p (G j z)) atTop
        (fun z => PParabolic.Equation.pFlux p (H z)) ∧
      Tendsto (fun j => eLpNorm
        (fun z => PParabolic.Equation.pFlux p (G j z)-PParabolic.Equation.pFlux p (H z))
        1 (volume.restrict K)) atTop (𝓝 0) ∧
      (∀ V : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        MemLp V p.q (volume.restrict K) →
        (∀ j, Integrable (fun z => inner ℝ (PParabolic.Equation.pFlux p (G j z)) (V z))
            (volume.restrict K)) ∧
        Integrable (fun z => inner ℝ (PParabolic.Equation.pFlux p (H z)) (V z))
          (volume.restrict K) ∧
        Tendsto (fun j => ∫ z in K,
          inner ℝ (PParabolic.Equation.pFlux p (G j z)) (V z)) atTop
          (𝓝 (∫ z in K,
            inner ℝ (PParabolic.Equation.pFlux p (H z)) (V z)))) := by
  obtain ⟨V, C, hV, hKV, hC, hVC, hCU⟩ := compact_open_neighborhood hU K hK hKU
  obtain ⟨lower, upper, hboundC⟩ := hbound C hC hCU
  have hVCmeasure : volume.restrict V ≤ volume.restrict C :=
    Measure.restrict_mono hVC le_rfl
  have hweakV (j : ℕ) : PParabolic.IsWeakSupersolutionWith p V (v j) (G j) :=
    (hweak j).restrict_open (hVC.trans hCU) hV
  have hboundV (j : ℕ) : ∀ᵐ z ∂volume.restrict V,
      lower ≤ v j z ∧ v j z ≤ upper := ae_mono hVCmeasure (hboundC j)
  have hlimV : ∀ᵐ z ∂volume.restrict V,
      Tendsto (fun j => v j z) atTop (𝓝 (u z)) :=
    ae_mono (Measure.restrict_mono (hVC.trans hCU) le_rfl) hlim
  obtain ⟨H, hweakH, houtputs⟩ :=
    local_gradient_stability_on_bounded_open hn p hp
      V hV v G u lower upper hweakV hboundV hlimV
  have houtputsK := houtputs K hK hKV
  exact ⟨V, C, hV, hKV, hC, hVC, hCU, H, hweakH, houtputsK⟩

private theorem cauchy_inMeasure_of_tendstoInMeasure {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] (μ : Measure α)
    (f : ℕ → α → E) (g : α → E)
    (hfg : TendstoInMeasure μ f atTop g) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun k : ℕ × ℕ => μ {z | ε ≤ ‖f k.1 z-f k.2 z‖}) atTop (𝓝 0) := by
  have hfst : Tendsto (fun k : ℕ × ℕ => k.1) atTop atTop := by
    rw [← Filter.prod_atTop_atTop_eq]
    exact Filter.tendsto_fst
  have hsnd : Tendsto (fun k : ℕ × ℕ => k.2) atTop atTop := by
    rw [← Filter.prod_atTop_atTop_eq]
    exact Filter.tendsto_snd
  intro ε hε
  let A : ℕ → Set α := fun j => {z | ε/2 ≤ ‖f j z-g z‖}
  have hhalf : Tendsto (fun j => μ (A j)) atTop (𝓝 0) := by
    have h := (tendstoInMeasure_iff_norm.mp hfg) (ε/2) (by linarith)
    simpa only [A] using h
  have hsum : Tendsto (fun k : ℕ × ℕ => μ (A k.1)+μ (A k.2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_add] using (hhalf.comp hfst).add (hhalf.comp hsnd)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le)
  intro k
  have hsub : {z | ε ≤ ‖f k.1 z-f k.2 z‖} ⊆ A k.1 ∪ A k.2 := by
    intro z hz
    by_contra hnot
    have hi : ‖f k.1 z-g z‖ < ε/2 := by
      have hnoti : z ∉ A k.1 := fun hmem => hnot (Or.inl hmem)
      exact lt_of_not_ge hnoti
    have hj : ‖f k.2 z-g z‖ < ε/2 := by
      have hnotj : z ∉ A k.2 := fun hmem => hnot (Or.inr hmem)
      exact lt_of_not_ge hnotj
    have htriangle : ‖f k.1 z-f k.2 z‖ ≤
        ‖f k.1 z-g z‖+‖f k.2 z-g z‖ := by
      calc
        ‖f k.1 z-f k.2 z‖ = ‖(f k.1 z-g z)-(f k.2 z-g z)‖ := by
          congr 1
          abel
        _ ≤ ‖f k.1 z-g z‖+‖f k.2 z-g z‖ := norm_sub_le _ _
    change ε ≤ ‖f k.1 z-f k.2 z‖ at hz
    linarith
  apply (measure_mono hsub).trans
  exact measure_union_le _ _

private theorem global_gradient_limit {n : ℕ} {p : PParabolic.Exponent}
    (hn : 2 ≤ n) (hp : PParabolic.IsWienerExponent n p)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (v : ℕ → PParabolic.Space n × ℝ → ℝ)
    (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hweak : ∀ j, PParabolic.IsWeakSupersolutionWith p U (v j) (G j))
    (hbound : ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ U →
      ∃ lower upper : ℝ, ∀ j, ∀ᵐ z ∂volume.restrict K,
        lower ≤ v j z ∧ v j z ≤ upper)
    (hlim : ∀ᵐ z ∂volume.restrict U,
      Tendsto (fun j => v j z) atTop (𝓝 (u z))) :
    ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      AEStronglyMeasurable H (volume.restrict U) ∧
      ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ U →
        MemLp H p.q (volume.restrict K) ∧
        Tendsto (fun j => eLpNorm (fun z => v j z-u z) p.q (volume.restrict K))
          atTop (𝓝 0) ∧
        Tendsto (fun j => eLpNorm (fun z => G j z-H z) 1 (volume.restrict K))
          atTop (𝓝 0) ∧
        TendstoInMeasure (volume.restrict K) G atTop H := by
  have hGbound (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K) (hKU : K ⊆ U) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ j, MemLp (G j) p.q (volume.restrict K) ∧
        eLpNorm (G j) p.q (volume.restrict K) ≤ ENNReal.ofReal C := by
    obtain ⟨V, C, hV, hKV, hC, hVC, hCU, Hloc, hweakLoc, hHloc, hboundGradient,
      hvalue, hL1, hsubseq, hGmeasure, hfluxMeasure, hfluxL1, hpair⟩ :=
      local_compact_limit hn hp U hU v G u hweak hbound hlim K hK hKU
    obtain ⟨Cbound, hCbound, hGbound⟩ := hboundGradient
    refine ⟨Cbound, hCbound, ?_⟩
    intro j
    have hsourceV := (hweak j).restrict_open (hVC.trans hCU) hV
    exact ⟨(hsourceV.1.memLp_compact hV hK hKV).2, hGbound j⟩
  have hGcauchy (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K) (hKU : K ⊆ U) :
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun k : ℕ × ℕ => (volume.restrict K)
          {z | ε ≤ ‖G k.1 z-G k.2 z‖}) atTop (𝓝 0) := by
    intro ε hε
    obtain ⟨V, C, hV, hKV, hC, hVC, hCU, Hloc, hweakLoc, hHloc, hboundGradient,
      hvalue, hL1, hsubseq, hGmeasure, hfluxMeasure, hfluxL1, hpair⟩ :=
      local_compact_limit hn hp U hU v G u hweak hbound hlim K hK hKU
    exact cauchy_inMeasure_of_tendstoInMeasure (volume.restrict K) G Hloc hGmeasure ε hε
  obtain ⟨H, hHm, hglobal⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_global_limit_of_compact_cauchy
      p U hU G hGbound hGcauchy
  refine ⟨H, hHm, ?_⟩
  intro K hK hKU
  obtain ⟨hH, hL1, hmeasure⟩ := hglobal K hK hKU
  obtain ⟨V, C, hV, hKV, hC, hVC, hCU, Hloc, hweakLoc, hHloc, hboundGradient,
    hvalue, hL1loc, hsubseq, hGmeasure, hfluxMeasure, hfluxL1, hpair⟩ :=
    local_compact_limit hn hp U hU v G u hweak hbound hlim K hK hKU
  exact ⟨hH, hvalue, hL1, hmeasure⟩

private theorem eLpNorm_interpolate {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} (f : α → E) {r s : ℝ}
    (hf : AEStronglyMeasurable f μ) (hr : 1 < r) (hrs : r < s) :
    eLpNorm f (ENNReal.ofReal r) μ ≤
      eLpNorm f 1 μ ^ ((s-r)/(r*(s-1))) *
        eLpNorm f (ENNReal.ofReal s) μ ^ ((s*(r-1))/(r*(s-1))) := by
  let a : ℝ := (s-r)/(s-1)
  let b : ℝ := (r-1)/(s-1)
  let θ : ℝ := a/r
  let γ : ℝ := b*s/r
  have hs : 0 < s := lt_trans (lt_trans (by norm_num) hr) hrs
  have hr0 : 0 < r := lt_trans (by norm_num) hr
  have hs1 : 0 < s-1 := by linarith
  have ha : 0 ≤ a := (div_pos (sub_pos.mpr hrs) hs1).le
  have hb : 0 ≤ b := (div_pos (sub_pos.mpr (by linarith)) hs1).le
  have hab : a+b=1 := by dsimp [a,b]; field_simp; ring
  have habs : a+s*b=r := by dsimp [a,b]; field_simp; ring
  have hpoint (x : α) :
      ‖f x‖ₑ^a * (‖f x‖ₑ^s)^b = ‖f x‖ₑ^r := by
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_add_of_nonneg a (s*b) ha (mul_nonneg hs.le hb), habs]
  have hholder := ENNReal.lintegral_mul_norm_pow_le hf.enorm (hf.enorm.pow_const s)
    ha hb hab
  simp_rw [hpoint] at hholder
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal
      (ne_of_gt (ENNReal.ofReal_pos.mpr hr0)) ENNReal.ofReal_ne_top hf,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal
      (ne_of_gt (ENNReal.ofReal_pos.mpr hs)) ENNReal.ofReal_ne_top hf]
  simp only [ENNReal.toReal_ofReal hr0.le, ENNReal.toReal_ofReal hs.le]
  norm_num
  calc
    (∫⁻ x, ‖f x‖ₑ^r ∂μ)^(r⁻¹) ≤
        ((∫⁻ x, ‖f x‖ₑ ∂μ)^a * (∫⁻ x, ‖f x‖ₑ^s ∂μ)^b)^(r⁻¹) :=
      ENNReal.rpow_le_rpow hholder (inv_nonneg.mpr hr0.le)
    _ = (∫⁻ x, ‖f x‖ₑ ∂μ)^θ * (∫⁻ x, ‖f x‖ₑ^s ∂μ)^(γ/s) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hr0.le),
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      rw [show a * r⁻¹ = θ by dsimp [θ, a]; field_simp,
        show b * r⁻¹ = γ/s by dsimp [γ, b]; field_simp]
    _ = _ := by
      rw [← ENNReal.rpow_mul]
      rw [show θ = (s-r)/(r*(s-1)) by dsimp [θ, a]; field_simp,
        show γ/s = (s⁻¹) * ((s*(r-1))/(r*(s-1))) by dsimp [γ, b]; field_simp]

private theorem tendsto_eLpNorm_q_zero_of_one_of_bounded
    {ι α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {f : ι → α → E} {l : Filter ι} {r s : ℝ}
    {M : ℝ≥0∞} (hr : 1 < r) (hrs : r < s) (hM : M ≠ ∞)
    (hf : ∀ i, AEStronglyMeasurable (f i) μ)
    (hbound : ∀ i, eLpNorm (f i) (ENNReal.ofReal s) μ ≤ M)
    (h1 : Tendsto (fun i => eLpNorm (f i) 1 μ) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm (f i) (ENNReal.ofReal r) μ) l (𝓝 0) := by
  let θ : ℝ := (s-r)/(r*(s-1))
  let γ : ℝ := (s*(r-1))/(r*(s-1))
  have hr0 : 0 < r := lt_trans (by norm_num) hr
  have hs : 0 < s := lt_trans hr0 hrs
  have hs1 : 0 < s-1 := by linarith
  have hθ : 0 < θ := by
    dsimp [θ]
    exact div_pos (sub_pos.mpr hrs) (mul_pos hr0 hs1)
  have hγ : 0 ≤ γ := by
    dsimp [γ]
    positivity
  have hlim := (ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos
    (ENNReal.rpow_ne_top_of_nonneg hγ hM) hθ).comp h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le) (Eventually.of_forall fun i => ?_)
  calc
    eLpNorm (f i) (ENNReal.ofReal r) μ ≤
        eLpNorm (f i) 1 μ ^ θ * eLpNorm (f i) (ENNReal.ofReal s) μ ^ γ := by
      simpa only [θ, γ] using eLpNorm_interpolate (f i) (hf i) hr hrs
    _ ≤ M ^ γ * eLpNorm (f i) 1 μ ^ θ := by
      rw [mul_comm]
      gcongr
      exact hbound i

private theorem tendsto_eLpNorm_q_zero_of_one_of_q_le_one
    {ι α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} [IsFiniteMeasure μ] {f : ι → α → E} {l : Filter ι}
    {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (hf : ∀ i, AEStronglyMeasurable (f i) μ)
    (h1 : Tendsto (fun i => eLpNorm (f i) 1 μ) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm (f i) (ENNReal.ofReal q) μ) l (𝓝 0) := by
  let C : ℝ≥0∞ := μ Set.univ ^ (1/q-1)
  have hpow : 0 ≤ 1/q-1 := by
    rw [sub_nonneg]
    exact (le_div_iff₀ hq).2 (by simpa using hq1)
  have hCtop : C ≠ ∞ := by
    dsimp [C]
    exact ENNReal.rpow_ne_top_of_nonneg hpow (measure_ne_top μ Set.univ)
  have hbound (i : ι) : eLpNorm (f i) (ENNReal.ofReal q) μ ≤
      eLpNorm (f i) 1 μ * C := by
    have hqEq : eLpNorm (f i) (ENNReal.ofReal q) μ = eLpNorm' (f i) q μ := by
      rw [eLpNorm_eq_eLpNorm' (ne_of_gt (ENNReal.ofReal_pos.mpr hq)) ENNReal.ofReal_ne_top (hf i)]
      simp [ENNReal.toReal_ofReal hq.le]
    have h1Eq : eLpNorm (f i) 1 μ = eLpNorm' (f i) 1 μ := by
      rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) (hf i)]
      norm_num
    rw [hqEq, h1Eq]
    calc
      eLpNorm' (f i) q μ ≤ eLpNorm' (f i) 1 μ * μ Set.univ ^ (1/q-1/1) := by
        exact eLpNorm'_le_eLpNorm'_mul_rpow_measure_univ hq hq1 (hf i)
      _ = eLpNorm' (f i) 1 μ * C := by simp [C]
  have hlim := ENNReal.Tendsto.mul_const h1 (Or.inr hCtop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hlim) (Eventually.of_forall fun _ => bot_le)
    (Eventually.of_forall fun i => hbound i)

private theorem global_coherent_gradient {n : ℕ} {p : PParabolic.Exponent}
    (hn : 2 ≤ n) (hp : PParabolic.IsWienerExponent n p)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (v : ℕ → PParabolic.Space n × ℝ → ℝ)
    (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hweak : ∀ j, PParabolic.IsWeakSupersolutionWith p U (v j) (G j))
    (hbound : ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ U →
      ∃ lower upper : ℝ, ∀ j, ∀ᵐ z ∂volume.restrict K,
        lower ≤ v j z ∧ v j z ≤ upper)
    (hlim : ∀ᵐ z ∂volume.restrict U,
      Tendsto (fun j => v j z) atTop (𝓝 (u z))) :
    ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u H ∧
      ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ U →
        MemLp H p.q (volume.restrict K) ∧
        Tendsto (fun j => eLpNorm (fun z => v j z-u z) p.q (volume.restrict K))
          atTop (𝓝 0) ∧
        Tendsto (fun j => eLpNorm (fun z => G j z-H z) 1 (volume.restrict K))
          atTop (𝓝 0) ∧
        TendstoInMeasure (volume.restrict K) G atTop H := by
  obtain ⟨H, hHm, hlocal⟩ := global_gradient_limit hn hp U hU v G u hweak hbound hlim
  have hcoherent : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u H := by
    refine ⟨hHm, ?_⟩
    intro D hD a b hab hK hKU
    let K := closure (PParabolic.spaceTimeCylinder D a b)
    have hK' : IsCompact K := by simpa only [K] using hK
    have hKU' : K ⊆ U := by simpa only [K] using hKU
    have hclosure :
        closure (PParabolic.spaceTimeCylinder D a b) = closure D ×ˢ Icc a b := by
      rw [PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo hab.ne]
    have hproj : Prod.fst '' (closure D ×ˢ Icc a b) = closure D := by
      ext x
      constructor
      · rintro ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
        exact hy
      · intro hx
        exact ⟨(x, a), ⟨hx, ⟨le_rfl, hab.le⟩⟩, rfl⟩
    have hDc : IsCompact (closure D) := by
      rw [← hproj, ← hclosure]
      exact hK'.image continuous_fst
    have hQraw : closure D ×ˢ Icc a b ⊆ U := by
      rw [← hclosure]
      exact hKU
    obtain ⟨V, C, hV, hKV, hC, hVC, hCU, Hloc, hweakLoc, hHloc, hboundGradient,
      hvalue, hL1loc, hsubseq, hGmeasure, hfluxMeasure, hfluxL1, hpair⟩ :=
      local_compact_limit hn hp U hU v G u hweak hbound hlim K hK' hKU'
    have hμle : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b ≤
        volume.restrict K := by
      rw [show PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b =
        volume.restrict (PParabolic.spaceTimeCylinder D a b) from
          Measure.prod_restrict D (Ioo a b)]
      exact Measure.restrict_mono subset_closure le_rfl
    have hvalueCylinder : Tendsto
        (fun j => eLpNorm (fun z => v j z-u z) p.q
          (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hvalue
        (fun _ => zero_le)
      intro j
      exact eLpNorm_mono_measure _ hμle
    obtain ⟨hHmem, _, hgradL1, _⟩ := hlocal K hK' hKU'
    have hgradCylinder : Tendsto
        (fun j => eLpNorm (fun z => G j z-H z) 1
          (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgradL1
        (fun _ => zero_le)
      intro j
      exact eLpNorm_mono_measure _ hμle
    have huMem : MemLp u p.q
        (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) :=
      ((hweakLoc.1.memLp_compact hV hK' hKV).1).mono_measure hμle
    have hHmemCylinder : MemLp H p.q
        (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) :=
      hHmem.mono_measure hμle
    exact PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.of_valueLp_gradientL1_limit
      p D (hDc.isBounded.subset subset_closure) a b v G u H
      (fun j => (hweak j).1.2.2 D hD hDc a b hab hQraw)
      huMem hHmemCylinder hvalueCylinder hgradCylinder
  exact ⟨H, hcoherent, hlocal⟩

private theorem global_gradient_with_q {n : ℕ} {p : PParabolic.Exponent}
    (hn : 2 ≤ n) (hp : PParabolic.IsWienerExponent n p)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (v : ℕ → PParabolic.Space n × ℝ → ℝ)
    (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hweak : ∀ j, PParabolic.IsWeakSupersolutionWith p U (v j) (G j))
    (hbound : ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ U →
      ∃ lower upper : ℝ, ∀ j, ∀ᵐ z ∂volume.restrict K,
        lower ≤ v j z ∧ v j z ≤ upper)
    (hlim : ∀ᵐ z ∂volume.restrict U,
      Tendsto (fun j => v j z) atTop (𝓝 (u z))) :
    ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u H ∧
      ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ U →
        MemLp H p.q (volume.restrict K) ∧
        Tendsto (fun j => eLpNorm (fun z => v j z-u z) p.q (volume.restrict K))
          atTop (𝓝 0) ∧
        Tendsto (fun j => eLpNorm (fun z => G j z-H z) 1 (volume.restrict K))
          atTop (𝓝 0) ∧
        TendstoInMeasure (volume.restrict K) G atTop H ∧
        (∀ q : ℝ, 0 < q → q < p.val →
          Tendsto (fun j => eLpNorm (fun z => G j z-H z) (ENNReal.ofReal q)
            (volume.restrict K))
            atTop (𝓝 0)) := by
  obtain ⟨H, hcoherent, hlocal⟩ :=
    global_coherent_gradient hn hp U hU v G u hweak hbound hlim
  refine ⟨H, hcoherent, ?_⟩
  intro K hK hKU
  obtain ⟨hH, hvalue, hL1, hmeasure⟩ := hlocal K hK hKU
  obtain ⟨V, C, hV, hKV, hC, hVC, hCU, Hloc, hweakLoc, hHloc,
    hboundGradient, _, _, _, _, _, _, _⟩ :=
      local_compact_limit hn hp U hU v G u hweak hbound hlim K hK hKU
  obtain ⟨Cbound, hCbound, hGbound⟩ := hboundGradient
  have hM : ENNReal.ofReal Cbound + eLpNorm H p.q (volume.restrict K) ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hH.eLpNorm_ne_top⟩
  have hdiffBound (j : ℕ) :
      eLpNorm (fun z => G j z-H z) p.q (volume.restrict K) ≤
        ENNReal.ofReal Cbound + eLpNorm H p.q (volume.restrict K) := by
    have hsourceV := (hweak j).restrict_open (hVC.trans hCU) hV
    have hGj : MemLp (G j) p.q (volume.restrict K) :=
      (hsourceV.1.memLp_compact hV hK hKV).2
    calc
      eLpNorm (fun z => G j z-H z) p.q (volume.restrict K) ≤
          eLpNorm (G j) p.q (volume.restrict K) + eLpNorm H p.q (volume.restrict K) :=
        eLpNorm_sub_le (Fact.out : 1 ≤ p.q)
      _ ≤ _ := add_le_add (hGbound j) le_rfl
  have hdiffSM (j : ℕ) : AEStronglyMeasurable (fun z => G j z-H z)
      (volume.restrict K) := by
    have hsourceV := (hweak j).restrict_open (hVC.trans hCU) hV
    have hGj : MemLp (G j) p.q (volume.restrict K) :=
      (hsourceV.1.memLp_compact hV hK hKV).2
    exact hGj.aestronglyMeasurable.sub hH.aestronglyMeasurable
  have hq (q : ℝ) (hqpos : 0 < q) (hqp : q < p.val) :
      Tendsto (fun j => eLpNorm (fun z => G j z-H z) (ENNReal.ofReal q)
        (volume.restrict K)) atTop (𝓝 0) := by
    by_cases hq1 : q ≤ 1
    · let : IsFiniteMeasure (volume.restrict K) :=
        isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
      exact tendsto_eLpNorm_q_zero_of_one_of_q_le_one hqpos hq1 hdiffSM hL1
    · have hqgt : 1 < q := lt_of_not_ge hq1
      exact tendsto_eLpNorm_q_zero_of_one_of_bounded hqgt hqp hM
        hdiffSM hdiffBound hL1
  exact ⟨hH, hvalue, hL1, hmeasure, hq⟩

/-- (arXiv:2610.26466v1, `subsec:capacity-foundations`) (manuscript, `lem:penalty`): Glue one
coherent limiting gradient on the full open set and use it for every compact-local
convergence conclusion.
-/
theorem exists_coherent_gradient_of_local_ae_limit {n : ℕ} {p : PParabolic.Exponent}
    (hn : 2 ≤ n) (hp : PParabolic.IsWienerExponent n p)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (v : ℕ → PParabolic.Space n × ℝ → ℝ)
    (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hweak : ∀ j, PParabolic.IsWeakSupersolutionWith p U (v j) (G j))
    (hbound : ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ U →
      ∃ lower upper : ℝ, ∀ j, ∀ᵐ z ∂volume.restrict K,
        lower ≤ v j z ∧ v j z ≤ upper)
    (hlim : ∀ᵐ z ∂volume.restrict U,
      Tendsto (fun j => v j z) atTop (𝓝 (u z))) :
    ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u H ∧
      ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ U →
        MemLp H p.q (volume.restrict K) ∧
        (∃ C : ℝ, 0 ≤ C ∧ ∀ j,
          eLpNorm (G j) p.q (volume.restrict K) ≤ ENNReal.ofReal C) ∧
        Tendsto (fun j => eLpNorm (fun z => v j z-u z) p.q (volume.restrict K))
          atTop (𝓝 0) ∧
        Tendsto (fun j => eLpNorm (fun z => G j z-H z) 1 (volume.restrict K))
          atTop (𝓝 0) ∧
        (∃ σ : ℕ → ℕ, StrictMono σ ∧
          ∀ᵐ z ∂volume.restrict K, Tendsto (fun j => G (σ j) z) atTop (𝓝 (H z))) ∧
        TendstoInMeasure (volume.restrict K) G atTop H ∧
        TendstoInMeasure (volume.restrict K)
          (fun j z => PParabolic.Equation.pFlux p (G j z)) atTop
          (fun z => PParabolic.Equation.pFlux p (H z)) ∧
        Tendsto (fun j => eLpNorm
          (fun z => PParabolic.Equation.pFlux p (G j z)-PParabolic.Equation.pFlux p (H z))
          1 (volume.restrict K)) atTop (𝓝 0) ∧
        (∀ W : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          MemLp W p.q (volume.restrict K) →
          (∀ j, Integrable (fun z => inner ℝ (PParabolic.Equation.pFlux p (G j z)) (W z))
              (volume.restrict K)) ∧
          Integrable (fun z => inner ℝ (PParabolic.Equation.pFlux p (H z)) (W z))
            (volume.restrict K) ∧
          Tendsto (fun j => ∫ z in K,
            inner ℝ (PParabolic.Equation.pFlux p (G j z)) (W z)) atTop
            (𝓝 (∫ z in K,
              inner ℝ (PParabolic.Equation.pFlux p (H z)) (W z)))) ∧
        (∀ q : ℝ, 0 < q → q < p.val →
          Tendsto (fun j => eLpNorm (fun z => G j z-H z) (ENNReal.ofReal q)
            (volume.restrict K))
            atTop (𝓝 0)) := by
  obtain ⟨H, hcoherent, hglobal⟩ :=
    global_gradient_with_q hn hp U hU v G u hweak hbound hlim
  refine ⟨H, hcoherent, ?_⟩
  intro K hK hKU
  obtain ⟨hH, hvalue, hL1, hmeasure, hq⟩ := hglobal K hK hKU
  obtain ⟨V, C, hV, hKV, hC, hVC, hCU, Hloc, hweakLoc, hHloc,
    hboundGradient, hvalueLoc, hL1loc, hsubseq, hGmeasure, hfluxMeasure,
    hfluxL1, hpair⟩ :=
      local_compact_limit hn hp U hU v G u hweak hbound hlim K hK hKU
  let μ := volume.restrict K
  have hGunique : Hloc =ᵐ[μ] H := tendstoInMeasure_ae_unique hGmeasure hmeasure
  have hfluxEq : (fun z => PParabolic.Equation.pFlux p (Hloc z)) =ᵐ[μ]
      fun z => PParabolic.Equation.pFlux p (H z) := by
    filter_upwards [hGunique] with z hz
    rw [hz]
  have hsubseqH : ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ᵐ z ∂μ, Tendsto (fun j => G (σ j) z) atTop (𝓝 (H z)) := by
    obtain ⟨σ, hσ, hseq⟩ := hsubseq
    refine ⟨σ, hσ, ?_⟩
    filter_upwards [hseq, hGunique] with z hz hzh
    simpa only [hzh] using hz
  have hfluxMeasureH : TendstoInMeasure μ
      (fun j z => PParabolic.Equation.pFlux p (G j z)) atTop
      (fun z => PParabolic.Equation.pFlux p (H z)) :=
    hfluxMeasure.congr_right hfluxEq
  have hfluxL1H : Tendsto (fun j => eLpNorm
      (fun z => PParabolic.Equation.pFlux p (G j z)-PParabolic.Equation.pFlux p (H z))
      1 μ) atTop (𝓝 0) := by
    apply hfluxL1.congr'
    filter_upwards [] with j
    apply eLpNorm_congr_ae
    filter_upwards [hGunique] with z hz
    simp only [hz]
  have hpairH : ∀ W : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      MemLp W p.q μ →
      (∀ j, Integrable (fun z => inner ℝ (PParabolic.Equation.pFlux p (G j z)) (W z)) μ) ∧
      Integrable (fun z => inner ℝ (PParabolic.Equation.pFlux p (H z)) (W z)) μ ∧
      Tendsto (fun j => ∫ z in K,
        inner ℝ (PParabolic.Equation.pFlux p (G j z)) (W z)) atTop
        (𝓝 (∫ z in K, inner ℝ (PParabolic.Equation.pFlux p (H z)) (W z))) := by
    intro W hW
    obtain ⟨hpairG, hpairLoc, hpairLimit⟩ := hpair W hW
    have hpairEq : (fun z => inner ℝ (PParabolic.Equation.pFlux p (Hloc z)) (W z)) =ᵐ[μ]
        fun z => inner ℝ (PParabolic.Equation.pFlux p (H z)) (W z) := by
      filter_upwards [hGunique] with z hz
      rw [hz]
    refine ⟨hpairG, hpairLoc.congr hpairEq, ?_⟩
    have hlimEq : (∫ z in K,
        inner ℝ (PParabolic.Equation.pFlux p (Hloc z)) (W z)) =
        ∫ z in K, inner ℝ (PParabolic.Equation.pFlux p (H z)) (W z) :=
      integral_congr_ae hpairEq
    rw [← hlimEq]
    exact hpairLimit
  exact ⟨hH, hboundGradient, hvalue, hL1, hsubseqH, hmeasure,
    hfluxMeasureH, hfluxL1H, hpairH, hq⟩


end PParabolic.Equation.LocalEnergy.Weak
