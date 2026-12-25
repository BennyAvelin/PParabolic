/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.Comparison.DifferenceEnergy.ZeroTraceL2
public import PParabolic.FunctionSpaces.ParabolicSobolev.Graph
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Equation.Weak.Basic.Definitions
import PParabolic.Equation.Weak.AveragedResidual.FluxLimit
import PParabolic.Equation.Weak.Basic.MeasureAdapters
import PParabolic.FunctionSpaces.Sobolev.Multiplier.SmoothSobolevMultiplier
import PParabolic.Dirichlet.BoxUnion.LocalGradientStability
import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.ProductAndPairing
import PParabolic.Equation.Weak.Basic.Profiles
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set MeasureTheory Wiener Wiener.LocalEnergy.Weak
open scoped ENNReal
namespace Wiener.Resolutivity.Dirichlet

/-- Repack an existing zero-trace/L² path into the literal source mixed graph.
The original value and zero-trace classes are retained pointwise. -/
private theorem dd51_repack_zeroTraceL2_path
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (Z : α → PParabolic.Comparison.Internal.zeroTraceL2Graph p hD)
    (hZ : MemLp Z p.q μ) :
    ∃ v : α → PParabolic.MixedGraph p hD,
      MemLp v p.q μ ∧
      (∀ t, (v t).val.fst = (Z t).val.1) ∧
      (∀ t, (v t).val.snd = (Z t).val.2) := by
  let ambient : PParabolic.Comparison.Internal.zeroTraceL2Graph p hD → WithLp 1 (PParabolic.FunctionSpaces.ZeroTraceClass p hD × PParabolic.FunctionSpaces.ValueLp D) :=
    fun z => WithLp.toLp 1 z.val
  let v : α → PParabolic.MixedGraph p hD := fun t => ⟨ambient (Z t), (Z t).property⟩
  have hambient : Continuous ambient :=
    WithLp.prod_continuous_toLp 1 _ _ |>.comp continuous_subtype_val
  have hsm : AEStronglyMeasurable (fun t => ambient (Z t)) μ :=
    hambient.comp_aestronglyMeasurable hZ.aestronglyMeasurable
  have hvsm : AEStronglyMeasurable v μ := by
    apply (Topology.IsEmbedding.aestronglyMeasurable_comp_iff
      Topology.IsEmbedding.subtypeVal).mp
    exact hsm.congr (Filter.Eventually.of_forall fun _ => rfl)
  have hfst (t : α) : (v t).val.fst = (Z t).val.1 := rfl
  have hsnd (t : α) : (v t).val.snd = (Z t).val.2 := rfl
  have hnorm : ∀ᵐ t ∂μ, ‖v t‖ ≤ 2 * ‖‖Z t‖‖ := by
    filter_upwards with t
    calc
      ‖v t‖ = ‖(v t).val.fst‖ + ‖(v t).val.snd‖ := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_norm p hD (v t)
      _ = ‖(Z t).val.1‖ + ‖(Z t).val.2‖ := by rw [hfst, hsnd]
      _ ≤ ‖Z t‖ + ‖Z t‖ := add_le_add
          ((norm_fst_le (Z t).val).trans_eq (by rfl))
          ((norm_snd_le (Z t).val).trans_eq (by rfl))
      _ = 2 * ‖‖Z t‖‖ := by
        have hnonneg : 0 ≤ ‖Z t‖ := norm_nonneg _
        simp only [Real.norm_eq_abs, abs_of_nonneg hnonneg]
        ring
  have hvmem : MemLp v p.q μ := hZ.norm.of_le_mul hvsm hnorm
  exact ⟨v, hvmem, hfst, hsnd⟩

/-- Glue almost-everywhere compatible zero-trace and Hilbert profiles. -/
private theorem dd51_glue_mixed_profiles
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (w : α → PParabolic.FunctionSpaces.ZeroTraceClass p hD) (L : α → PParabolic.FunctionSpaces.ValueLp D)
    (hw : MemLp w p.q μ) (hL : MemLp L p.q μ) (hL2 : MemLp L 2 μ)
    (hcompat : ∀ᵐ t ∂μ, ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] L t) :
    ∃ v : α → PParabolic.MixedGraph p hD,
      MemLp v p.q μ ∧ MemLp (fun t => (v t).val.snd) 2 μ ∧
      (∀ᵐ t ∂μ, (v t).val.fst = w t ∧ (v t).val.snd = L t) := by
  classical
  let P : α → PParabolic.FunctionSpaces.ZeroTraceClass p hD × PParabolic.FunctionSpaces.ValueLp D := fun t => (w t, L t)
  have hP : MemLp P p.q μ := by
    apply (hw.norm.add hL.norm).mono' (hw.aestronglyMeasurable.prodMk hL.aestronglyMeasurable)
    filter_upwards with t
    rw [Prod.norm_def]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _))
  have hg : ∀ᵐ t ∂μ, ∃ z : PParabolic.Comparison.Internal.zeroTraceL2Graph p hD, z.val = P t := by
    filter_upwards [hcompat] with t ht
    exact ⟨⟨P t, ht⟩, rfl⟩
  obtain ⟨Z, hZ⟩ := Filter.skolem.mp hg
  have hZv : (fun t => (Z t).val) =ᵐ[μ] P := hZ
  have hZm : AEStronglyMeasurable Z μ :=
    Topology.IsEmbedding.aestronglyMeasurable_comp_iff
      Topology.IsEmbedding.subtypeVal |>.mp (hP.aestronglyMeasurable.congr hZv.symm)
  have hZp : MemLp Z p.q μ := hP.congr_norm hZm (hZv.symm.fun_comp norm)
  obtain ⟨v, hv, hfst, hsnd⟩ := dd51_repack_zeroTraceL2_path p hD Z hZp
  refine ⟨v, hv, ?_, ?_⟩
  · apply hL2.ae_eq
    filter_upwards [hZv] with t ht
    rw [hsnd, ht]
  · filter_upwards [hZv] with t ht
    rw [hfst, hsnd, ht]
    exact ⟨rfl, rfl⟩

/-- A bounded jointly measurable source lifts to compatible mixed profiles. -/
private theorem dd51_glue_bounded_source
    {n : ℕ} (b T : ℝ) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D)
    (w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.ZeroTraceClass p hD) (hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (hf : AEStronglyMeasurable f ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
    (C : ℝ) (hbound : ∀ᵐ y ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T), ‖f y‖ ≤ C)
    (hcompat : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => f (x,t)) :
    ∃ v : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.MixedGraph p hD,
      MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧ MemLp (fun t => (v t).val.snd) 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (v t).val.fst = w t ∧
        ((v t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => f (x,t)) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  have hf2 : MemLp f 2 ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :=
    (memLp_top_of_bound hf C hbound).mono_exponent le_top
  obtain ⟨e, he, _⟩ := PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_spaceTimeLp_isometry D b T
    (E := ℝ) 2 (by norm_num)
  let F := hf2.toLp f
  let L := fun t => e F t
  have hL2 : MemLp L 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := Lp.memLp _
  have hLs : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (L t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => f (x,t) := by
    filter_upwards [he F, PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hf2.coeFn_toLp] with t ht hs
    exact ht.trans hs
  have hconst : MemLp (fun _ : PParabolic.Space n => C) 2 (PParabolic.FunctionSpaces.spatialMeasure D) := memLp_const C
  let K : PParabolic.FunctionSpaces.ValueLp D := hconst.toLp (fun _ => C)
  have hbn : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ‖L t‖ ≤ ‖K‖ := by
    filter_upwards [hLs, PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hbound] with t ht hb
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [ht, hb, hconst.coeFn_toLp] with x hx hb hxK
    change ‖L t x‖ ≤ ‖K x‖
    rw [hx, hxK]
    exact hb.trans (le_abs_self C)
  have hLp : MemLp L p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := (memLp_top_of_bound hL2.aestronglyMeasurable ‖K‖ hbn).mono_exponent le_top
  have hmatch : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] L t := by
    filter_upwards [hcompat, hLs] with t hwf hLf
    exact hwf.trans hLf.symm
  obtain ⟨v, hv, hv2, he⟩ := dd51_glue_mixed_profiles p hD w L hw hLp hL2 hmatch
  refine ⟨v, hv, hv2, ?_⟩
  filter_upwards [he, hLs] with t ht hs
  exact ⟨ht.1, by rw [ht.2]; exact hs⟩

/-- A fixed product cutoff lifts a source Sobolev profile to the mixed graph. -/
private theorem dd51_lift_cutoff_profile
    {n : ℕ} (b T : ℝ) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D)
    (q : PParabolic.Space n → ℝ) (hq : ContDiff ℝ 1 q)
    (hcq : HasCompactSupport q) (hsq : tsupport q ⊆ D)
    (Cq Cg : ℝ) (hCq : 0 ≤ Cq) (hCg : 0 ≤ Cg)
    (hqbound : ∀ x, ‖q x‖ ≤ Cq)
    (hgBound : ∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient q x‖ ≤ Cg)
    (η : ℝ → ℝ) (hη : ContDiff ℝ 1 η) (hcη : HasCompactSupport η)
    (z : ℝ → PParabolic.Sobolev p hD)
    (hz : MemLp z p.q (volume.restrict (Set.Ioo b T)))
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hprofile : ∀ᵐ t ∂volume.restrict (Set.Ioo b T),
      ((z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => u (x,t)) ∧
      ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => G (x,t)))
    (hf : AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
      η y.2.val * q y.1 * u (y.1,y.2.val))
      ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
    (C : ℝ) (hbound : ∀ᵐ y ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
      ‖η y.2.val * q y.1 * u (y.1,y.2.val)‖ ≤ C) :
    ∃ v : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.MixedGraph p hD,
      MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      MemLp (fun t => (v t).val.snd) 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (((v t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          fun x => η t.val * q x * u (x,t.val)) ∧
        (((v t).val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          fun x => η t.val • (q x • G (x,t.val) + u (x,t.val) •
            PParabolic.FunctionSpaces.smoothSpatialGradient q x)) := by
  obtain ⟨Tcut, hcut, hw⟩ := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd51_timeWeighted_zeroTrace_profile p hD b T q hq hcq hsq
    Cq Cg hCq hCg hqbound hgBound η hη hcη z hz
  let w := fun t : PParabolic.FunctionSpaces.Evolution.Time b T => η t.val • Tcut (z t.val)
  have hwm : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mpr hw
  have hprofiles := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr hprofile
  have hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => η t.val * q x * u (x,t.val) := by
    filter_upwards [hprofiles] with t ht
    filter_upwards [(hcut (z t.val)).1, ht.1,
      Lp.coeFn_smul (η t.val) (Tcut (z t.val)).val.fst] with x hcutx hzx hsm
    change (η t.val • (Tcut (z t.val)).val.fst) x = _
    rw [hsm, Pi.smul_apply, smul_eq_mul, hcutx, hzx]
    ring
  obtain ⟨v, hv, hv2, hvshare⟩ := dd51_glue_bounded_source b T p hD hDb w hwm _ hf C hbound hshare
  refine ⟨v, hv, hv2, ?_⟩
  filter_upwards [hvshare, hprofiles] with t ht hp
  refine ⟨ht.2, ?_⟩
  rw [ht.1]
  filter_upwards [(hcut (z t.val)).2, hp.1, hp.2,
    Lp.coeFn_smul (η t.val) (Tcut (z t.val)).val.snd] with x hcutx hzx hGx hsm
  change (η t.val • (Tcut (z t.val)).val.snd) x = _
  rw [hsm, Pi.smul_apply, hcutx, hzx, hGx]

/-- The difference retains the coherent spatial gradients and has a matching Sobolev profile. -/
private theorem dd51_difference_profile
    {n : ℕ} (p : PParabolic.Exponent) {U : Set (PParabolic.Space n × ℝ)}
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (b T : ℝ) (hbt : b < T)
    (hcompact : IsCompact (closure (PParabolic.spaceTimeCylinder D b T)))
    (hsubset : closure (PParabolic.spaceTimeCylinder D b T) ⊆ U)
    (u₁ u₂ : PParabolic.Space n × ℝ → ℝ)
    (hu₁ : PParabolic.IsWeakSolution p U u₁) (hu₂ : PParabolic.IsWeakSolution p U u₂) :
    ∃ (G₁ G₂ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (z : ℝ → PParabolic.Sobolev p hD),
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u₁ G₁ ∧ PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u₂ G₂ ∧
      MemLp (fun y => u₁ y-u₂ y) p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ∧
      MemLp z p.q (volume.restrict (Ioo b T)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo b T),
        ((z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => u₁ (x,t)-u₂ (x,t)) ∧
        ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => G₁ (x,t)-G₂ (x,t)) := by
  obtain ⟨G₁, hG₁, _⟩ := hu₁.2
  obtain ⟨G₂, hG₂, _⟩ := hu₂.2
  have hE₁ : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u₁ G₁ := hG₁.2 D hD b T hbt hcompact hsubset
  have hE₂ : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u₂ G₂ := hG₂.2 D hD b T hbt hcompact hsubset
  have hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T (fun y => u₁ y-u₂ y) (fun y => G₁ y-G₂ y) :=
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.sub_value_gradient hD hDb hE₁ hE₂
  obtain ⟨z, hz, hprofile⟩ := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.exists_profile (h := hE) hD hDb)
  exact ⟨G₁, G₂, z, hG₁, hG₂, hE.value_memLp, hz, hprofile⟩

/-- The actual cutoff difference is jointly measurable and uniformly bounded. -/
private theorem dd51_bounded_product_data
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (b T : ℝ)
    (u₁ u₂ : PParabolic.Space n × ℝ → ℝ)
    (hmem : MemLp (fun y => u₁ y-u₂ y) p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (M : ℝ) (hM : 0 ≤ M)
    (hbounded : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, ‖u₁ y‖ ≤ M ∧ ‖u₂ y‖ ≤ M)
    (q : PParabolic.Space n → ℝ) (hq : ContDiff ℝ 1 q) (η : ℝ → ℝ) (hη : ContDiff ℝ 1 η)
    (hηbound : ∀ t, ‖η t‖ ≤ 1) (hqone : ∀ x, ‖q x‖ ≤ 1) :
    AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
      η y.2.val * q y.1 * (u₁ (y.1,y.2.val)-u₂ (y.1,y.2.val)))
      ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) ∧
    (∀ᵐ y ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
      ‖η y.2.val * q y.1 * (u₁ (y.1,y.2.val)-u₂ (y.1,y.2.val))‖ ≤ 2*M) := by
  have hm := PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mpr hmem
  constructor
  · exact (((hη.continuous.comp (continuous_subtype_val.comp continuous_snd)).mul
      (hq.continuous.comp continuous_fst)).aestronglyMeasurable).mul hm.aestronglyMeasurable
  · have ht := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mpr hbounded
    filter_upwards [ht] with y hy
    rw [norm_mul, norm_mul]
    have hu : ‖u₁ (y.1,y.2.val)-u₂ (y.1,y.2.val)‖ ≤ 2*M := by
      calc
        _ ≤ ‖u₁ (y.1,y.2.val)‖ + ‖u₂ (y.1,y.2.val)‖ := norm_sub_le _ _
        _ ≤ 2*M := by linarith [hy.1, hy.2]
    have hh : ‖η y.2.val‖ * ‖q y.1‖ ≤ 1 :=
      mul_le_one₀ (hηbound _) (norm_nonneg _) (hqone _)
    exact (mul_le_mul_of_nonneg_left hu (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans
      (by simpa using mul_le_mul_of_nonneg_right hh (show 0 ≤ 2*M by positivity))

/-- A compactly supported smooth spatial cutoff has bounded gradient. -/
private theorem dd51_cutoff_gradient_bound {n : ℕ} (q : PParabolic.Space n → ℝ)
    (hq : ContDiff ℝ 1 q) (hcq : HasCompactSupport q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient q x‖ ≤ C := by
  have hgc : Continuous (PParabolic.FunctionSpaces.smoothSpatialGradient q) :=
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient hq
  have hgs : HasCompactSupport (PParabolic.FunctionSpaces.smoothSpatialGradient q) :=
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.hasCompactSupport_spatialGradient hcq
  obtain ⟨C, hC⟩ := hgc.norm.bddAbove_range_of_hasCompactSupport hgs.norm
  exact ⟨C, (norm_nonneg (PParabolic.FunctionSpaces.smoothSpatialGradient q 0)).trans (hC (mem_range_self 0)),
    fun x => hC (mem_range_self x)⟩

/-- A coherent-gradient pair supplies the local difference profile. -/
private theorem dd51_fixed_difference_profile
    {n : ℕ} (p : PParabolic.Exponent) {U : Set (PParabolic.Space n × ℝ)} {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) (b T : ℝ) (hbt : b < T)
    (hcompact : IsCompact (closure (PParabolic.spaceTimeCylinder D b T)))
    (hsubset : closure (PParabolic.spaceTimeCylinder D b T) ⊆ U)
    (u₁ u₂ : PParabolic.Space n × ℝ → ℝ) (G₁ G₂ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG₁ : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u₁ G₁)
    (hG₂ : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u₂ G₂) :
    MemLp (fun y => u₁ y-u₂ y) p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ∧
    ∃ z : ℝ → PParabolic.Sobolev p hD, MemLp z p.q (volume.restrict (Ioo b T)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo b T),
        ((z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => u₁ (x,t)-u₂ (x,t)) ∧
        ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => G₁ (x,t)-G₂ (x,t)) := by
  have hE₁ : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u₁ G₁ := hG₁.2 D hD b T hbt hcompact hsubset
  have hE₂ : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u₂ G₂ := hG₂.2 D hD b T hbt hcompact hsubset
  have hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T (fun y => u₁ y-u₂ y) (fun y => G₁ y-G₂ y) :=
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.sub_value_gradient hD hDb hE₁ hE₂
  obtain ⟨z, hz, hprofile⟩ := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.exists_profile (h := hE) hD hDb)
  exact ⟨hE.value_memLp, z, hz, hprofile⟩

private theorem dd51_lift_difference_profile
    {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (b T : ℝ)
    (u₁ u₂ : PParabolic.Space n × ℝ → ℝ)
    (G₁ G₂ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (z : ℝ → PParabolic.Sobolev p hD)
    (hz : MemLp z p.q (volume.restrict (Ioo b T)))
    (hprofile : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ((z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => u₁ (x,t)-u₂ (x,t)) ∧
      ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => G₁ (x,t)-G₂ (x,t)))
    (hmem : MemLp (fun y => u₁ y-u₂ y) p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (M : ℝ) (hM : 0 ≤ M)
    (hbounded : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, ‖u₁ y‖ ≤ M ∧ ‖u₂ y‖ ≤ M)
    (q : PParabolic.Space n → ℝ) (hq : ContDiff ℝ 1 q)
    (hcq : HasCompactSupport q) (hsq : tsupport q ⊆ D) (hqone : ∀ x, ‖q x‖ ≤ 1)
    (η : ℝ → ℝ) (hη : ContDiff ℝ 1 η) (hcη : HasCompactSupport η)
    (hηbound : ∀ t, ‖η t‖ ≤ 1) :
    ∃ v : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.MixedGraph p hD,
      MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      MemLp (fun t => (v t).val.snd) 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (((v t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          fun x => η t.val * q x * (u₁ (x,t.val)-u₂ (x,t.val))) ∧
        (((v t).val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          fun x => η t.val • (q x • (G₁ (x,t.val)-G₂ (x,t.val)) +
            (u₁ (x,t.val)-u₂ (x,t.val)) • PParabolic.FunctionSpaces.smoothSpatialGradient q x)) := by
  obtain ⟨Cg, hCg0, hCgAll⟩ := dd51_cutoff_gradient_bound (n := n) q hq hcq
  obtain ⟨hf, hb⟩ := dd51_bounded_product_data p b T u₁ u₂ hmem M hM
    hbounded q hq η hη hηbound hqone
  exact dd51_lift_cutoff_profile b T p hD hDb q hq hcq hsq 1 Cg (by norm_num) hCg0
    hqone hCgAll η hη hcη z hz (fun y => u₁ y-u₂ y) (fun y => G₁ y-G₂ y)
    hprofile hf (2*M) hb

/-- The fixed cutoff of the original bounded solution difference is a mixed-graph path. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd51_original_difference_path
    {n : ℕ} (p : PParabolic.Exponent) {U : Set (PParabolic.Space n × ℝ)}
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (b T : ℝ) (hbt : b < T)
    (hcompact : IsCompact (closure (PParabolic.spaceTimeCylinder D b T)))
    (hsubset : closure (PParabolic.spaceTimeCylinder D b T) ⊆ U)
    (u₁ u₂ : PParabolic.Space n × ℝ → ℝ)
    (G₁ G₂ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG₁ : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u₁ G₁)
    (hG₂ : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u₂ G₂)
    (M : ℝ) (hM : 0 ≤ M)
    (hbounded : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, ‖u₁ y‖ ≤ M ∧ ‖u₂ y‖ ≤ M)
    (q : PParabolic.Space n → ℝ) (hq : ContDiff ℝ 1 q)
    (hcq : HasCompactSupport q) (hsq : tsupport q ⊆ D) (hqone : ∀ x, ‖q x‖ ≤ 1)
    (η : ℝ → ℝ) (hη : ContDiff ℝ 1 η) (hcη : HasCompactSupport η)
    (hηbound : ∀ t, ‖η t‖ ≤ 1) :
    ∃ v : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.MixedGraph p hD,
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u₁ G₁ ∧ PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u₂ G₂ ∧
      MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      MemLp (fun t => (v t).val.snd) 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (((v t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          fun x => η t.val * q x * (u₁ (x,t.val)-u₂ (x,t.val))) ∧
        (((v t).val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          fun x => η t.val • (q x • (G₁ (x,t.val)-G₂ (x,t.val)) +
            (u₁ (x,t.val)-u₂ (x,t.val)) • PParabolic.FunctionSpaces.smoothSpatialGradient q x)) := by
  obtain ⟨hmem, z, hz, hprofile⟩ := Wiener.Resolutivity.Dirichlet.dd51_fixed_difference_profile p hD hDb b T hbt
    hcompact hsubset u₁ u₂ G₁ G₂ hG₁ hG₂
  obtain ⟨v, hv, hv2, hvform⟩ := Wiener.Resolutivity.Dirichlet.dd51_lift_difference_profile p hD hDb b T u₁ u₂ G₁ G₂
    z hz hprofile hmem M hM hbounded q hq hcq hsq hqone η hη hcη hηbound
  exact ⟨v, hG₁, hG₂, hv, hv2, hvform⟩

end Wiener.Resolutivity.Dirichlet
end
