/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Analysis.LpSections
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.L1Sections
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.LebesgueTime
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set Filter MeasureTheory Wiener.LocalEnergy.Weak
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- The actual zero extension has L1 spatial sections and all positive-radius Lebesgue times. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_boundary_L1_time_profile {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a b : ℝ}
    (uraw : PParabolic.Space n × ℝ → ℝ) (hsolution : PParabolic.IsWeakSolution p (PParabolic.spaceTimeCylinder D a b) uraw)
    (M : ℝ) (hM : ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder D a b), |uraw z| ≤ M)
    (k : ℝ) (Q : Set (PParabolic.Space n × ℝ)) (hQtime : Q ⊆ univ ×ˢ Ioo a b)
    (K : Set (PParabolic.Space n)) (hK : IsCompact K) (c d : ℝ) (_hcd : c < d)
    (hKQ : K ×ˢ Icc c d ⊆ Q) :
    let v : PParabolic.Space n × ℝ → ℝ := fun z => D.indicator (fun x => max (uraw (x,z.2)-k) 0) z.1
    Integrable (fun z : PParabolic.Space n × ℝ => v z) (volume.restrict (K ×ˢ Ioo c d)) ∧
    ∃ V : ℝ → Lp ℝ 1 (volume.restrict K),
      MemLp V 1 (volume.restrict (Ioo c d)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo c d), (V t : PParabolic.Space n → ℝ) =ᵐ[volume.restrict K]
        fun x => v (x,t)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo c d), Tendsto (fun r : ℝ => (2*r)⁻¹ *
        ∫ s in Ioo (t-r) (t+r), ‖V s - V t‖) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
  classical
  let E := PParabolic.spaceTimeCylinder D a b
  let v : PParabolic.Space n × ℝ → ℝ := fun z => D.indicator (fun x => max (uraw (x,z.2)-k) 0) z.1
  let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict (K ×ˢ Ioo c d)
  let : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo c d)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hμ : μ = (volume.restrict K).prod (volume.restrict (Ioo c d)) := by
    dsimp only [μ]
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  let : IsFiniteMeasure μ := by rw [hμ]; infer_instance
  have hEmeas : MeasurableSet E := hD.measurableSet.prod measurableSet_Ioo
  have hKmeas : MeasurableSet (K ×ˢ Ioo c d) := hK.isClosed.measurableSet.prod measurableSet_Ioo
  let u0 := hsolution.1.1.mk uraw
  have hu0 : StronglyMeasurable u0 := hsolution.1.1.stronglyMeasurable_mk
  have heq : ∀ᵐ z ∂volume, z ∈ E → uraw z = u0 z :=
    (ae_restrict_iff' hEmeas).1 hsolution.1.1.ae_eq_mk
  have hbound : ∀ᵐ z ∂volume, z ∈ E → |uraw z| ≤ M := (ae_restrict_iff' hEmeas).1 hM
  let v0 : PParabolic.Space n × ℝ → ℝ := fun z => if z.1 ∈ D then max (u0 z-k) 0 else 0
  have hv0 : StronglyMeasurable v0 := by
    have hm : MeasurableSet {z : PParabolic.Space n × ℝ | z.1 ∈ D} := hD.measurableSet.preimage measurable_fst
    have hv : StronglyMeasurable (fun z => max (u0 z-k) 0) :=
      (LipschitzWith.id.max_const (0 : ℝ)).continuous.comp_stronglyMeasurable
        (hu0.sub stronglyMeasurable_const)
    exact hv.piecewise hm stronglyMeasurable_const
  have hvEq : v =ᵐ[μ] v0 := by
    filter_upwards [ae_mono Measure.restrict_le_self heq, ae_restrict_mem hKmeas] with z hz hzK
    by_cases hzD : z.1 ∈ D
    · have hzQ : z ∈ Q := hKQ ⟨hzK.1,⟨hzK.2.1.le,hzK.2.2.le⟩⟩
      have hzE : z ∈ E := ⟨hzD,(hQtime hzQ).2⟩
      change D.indicator (fun x => max (uraw (x,z.2)-k) 0) z.1 =
        if z.1 ∈ D then max (u0 z-k) 0 else 0
      rw [indicator_of_mem hzD, if_pos hzD, hz hzE]
    · change D.indicator (fun x => max (uraw (x,z.2)-k) 0) z.1 =
        if z.1 ∈ D then max (u0 z-k) 0 else 0
      rw [indicator_of_notMem hzD, if_neg hzD]
  have hvBound : ∀ᵐ z ∂μ, ‖v z‖ ≤ |M|+|k| := by
    filter_upwards [ae_mono Measure.restrict_le_self hbound, ae_restrict_mem hKmeas] with z hz hzK
    by_cases hzD : z.1 ∈ D
    · have hzQ : z ∈ Q := hKQ ⟨hzK.1,⟨hzK.2.1.le,hzK.2.2.le⟩⟩
      have hzE : z ∈ E := ⟨hzD,(hQtime hzQ).2⟩
      rw [show v z = max (uraw z-k) 0 from indicator_of_mem hzD _]
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      apply max_le
      · calc
          uraw z-k ≤ |uraw z-k| := le_abs_self _
          _ ≤ |uraw z|+|k| := abs_sub _ _
          _ ≤ |M|+|k| := add_le_add (hz hzE |>.trans (le_abs_self M)) le_rfl
      · exact add_nonneg (abs_nonneg M) (abs_nonneg k)
    · rw [show v z = 0 from indicator_of_notMem hzD _]
      simp only [norm_zero]
      exact add_nonneg (abs_nonneg M) (abs_nonneg k)
  have hvLp : MemLp v p.q μ :=
    MemLp.of_bound (hv0.aestronglyMeasurable.congr hvEq.symm) (|M|+|k|) hvBound
  have hvInt : Integrable v μ := (hvLp.mono_exponent p.q_one_lt.le).integrable le_rfl
  have hvProd : MemLp v p.q ((volume.restrict K).prod (volume.restrict (Ioo c d))) := hμ ▸ hvLp
  obtain ⟨V,hV,hVsec⟩ := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.exists_bochner_L1_profile_of_product_Lp
    (volume.restrict K) (volume.restrict (Ioo c d)) p v hvProd
  refine ⟨hvInt, V,hV,hVsec,?_⟩
  exact PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.bochner_symmetric_lebesgue_times c d V (memLp_one_iff_integrable.mp hV)
end Wiener.Resolutivity.Dirichlet
