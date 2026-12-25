/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.ConjugateExponent
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-! Reindexing and zero extension between a finite interval and its time ray. -/

@[expose] public section
noncomputable section
section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology
namespace PParabolic.FunctionSpaces.Internal.Evolution
private abbrev intervalMeasure (b T : ℝ) : Measure ℝ := volume.restrict (Ioo b T)

end PParabolic.FunctionSpaces.Internal.Evolution
end

section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology
namespace PParabolic.FunctionSpaces.Internal.Evolution
private abbrev rayMeasure (b : ℝ) : Measure ℝ := volume.restrict (Ioi b)


end PParabolic.FunctionSpaces.Internal.Evolution
end

section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology
namespace PParabolic.FunctionSpaces.Internal.Evolution
/-- Isometric reindexing, zero extension, and contractive restriction relate
the finite-interval and ray carriers. -/
structure RayIntervalTransport (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : PParabolic.Exponent) (b T : ℝ) where
  /-- The isometric reindexing from the real interval to its time subtype. -/
  reindex : Lp E r.q (volume.restrict (Ioo b T)) ≃ₗᵢ[ℝ]
    Lp E r.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
  /-- The isometric zero extension from the finite interval to the ray. -/
  extension : Lp E r.q (volume.restrict (Ioo b T)) →ₗᵢ[ℝ] Lp E r.q (volume.restrict (Ioi b))
  /-- The contractive restriction from the ray to the finite interval. -/
  restriction : Lp E r.q (volume.restrict (Ioi b)) →L[ℝ] Lp E r.q (volume.restrict (Ioo b T))
  /-- The almost everywhere representative formula for reindexing. -/
  reindex_ae : ∀ u, (reindex u : PParabolic.FunctionSpaces.Evolution.Time b T → E)
    =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T] fun t => u t.val
  /-- The almost everywhere indicator formula for zero extension. -/
  extension_ae : ∀ u, (extension u : ℝ → E) =ᵐ[volume.restrict (Ioi b)]
    (Ioo b T).indicator u
  /-- The almost everywhere restriction formula on the finite interval. -/
  restriction_ae : ∀ u, (restriction u : ℝ → E) =ᵐ[volume.restrict (Ioo b T)] u
  /-- The norm bound for the contractive restriction. -/
  restriction_norm : ‖restriction‖ ≤ 1
  /-- Restriction is a left inverse to zero extension. -/
  left_inverse : ∀ u, restriction (extension u) = u

end PParabolic.FunctionSpaces.Internal.Evolution
end

section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology
namespace PParabolic.FunctionSpaces.Internal.Evolution
private theorem time_value_measurePreserving (b T : ℝ) :
    MeasurePreserving (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) (PParabolic.FunctionSpaces.Internal.Evolution.intervalMeasure b T) := by
  change MeasurePreserving (Subtype.val : Set.Ioo b T → ℝ)
    (volume.comap (Subtype.val : Set.Ioo b T → ℝ)) (volume.restrict (Ioo b T))
  exact measurePreserving_subtype_coe measurableSet_Ioo

end PParabolic.FunctionSpaces.Internal.Evolution
end

section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology
namespace PParabolic.FunctionSpaces.Internal.Evolution
private def timeInverse {b T : ℝ} (hbt : b < T) :
    ℝ → PParabolic.FunctionSpaces.Evolution.Time b T := by
  let : Nonempty (PParabolic.FunctionSpaces.Evolution.Time b T) :=
    ⟨⟨(b + T) / 2, by constructor <;> linarith⟩⟩
  exact (MeasurableEmbedding.subtype_coe (α := ℝ) (s := Ioo b T) measurableSet_Ioo).invFun

end PParabolic.FunctionSpaces.Internal.Evolution
end

section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology
namespace PParabolic.FunctionSpaces.Internal.Evolution
private theorem time_inverse_measurePreserving {b T : ℝ} (hbt : b < T) :
    MeasurePreserving (PParabolic.FunctionSpaces.Internal.Evolution.timeInverse hbt) (PParabolic.FunctionSpaces.Internal.Evolution.intervalMeasure b T)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  let : Nonempty (PParabolic.FunctionSpaces.Evolution.Time b T) :=
    ⟨⟨(b + T) / 2, by constructor <;> linarith⟩⟩
  let e : MeasurableEmbedding (Subtype.val : Set.Ioo b T → ℝ) :=
    MeasurableEmbedding.subtype_coe (α := ℝ) (s := Ioo b T) measurableSet_Ioo
  have htime : MeasurePreserving (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) (PParabolic.FunctionSpaces.Internal.Evolution.intervalMeasure b T) :=
    PParabolic.FunctionSpaces.Internal.Evolution.time_value_measurePreserving b T
  change MeasurePreserving e.invFun (PParabolic.FunctionSpaces.Internal.Evolution.intervalMeasure b T)
    (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
  refine ⟨e.measurable_invFun, ?_⟩
  calc
    Measure.map e.invFun (PParabolic.FunctionSpaces.Internal.Evolution.intervalMeasure b T) =
        Measure.map e.invFun (Measure.map (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
          (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) := by rw [htime.map_eq]
    _ = Measure.map (e.invFun ∘ (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ))
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
          rw [Measure.map_map e.measurable_invFun measurable_subtype_coe]
    _ = PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
      have heq : e.invFun ∘ (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) = id :=
        funext e.leftInverse_invFun
      rw [heq, Measure.map_id]

end PParabolic.FunctionSpaces.Internal.Evolution
end

section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology
namespace PParabolic.FunctionSpaces.Internal.Evolution
private theorem time_inverse_val {b T : ℝ} (hbt : b < T)
    (t : PParabolic.FunctionSpaces.Evolution.Time b T) : PParabolic.FunctionSpaces.Internal.Evolution.timeInverse hbt t.val = t := by
  let : Nonempty (PParabolic.FunctionSpaces.Evolution.Time b T) :=
    ⟨⟨(b + T) / 2, by constructor <;> linarith⟩⟩
  change (MeasurableEmbedding.subtype_coe (α := ℝ) (s := Ioo b T)
    measurableSet_Ioo).invFun t.val = t
  exact (MeasurableEmbedding.subtype_coe (α := ℝ) (s := Ioo b T)
    measurableSet_Ioo).leftInverse_invFun t

end PParabolic.FunctionSpaces.Internal.Evolution
end

section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology
namespace PParabolic.FunctionSpaces.Internal.Evolution
private theorem time_inverse_coe {b T : ℝ} (hbt : b < T) {x : ℝ}
    (hx : x ∈ Ioo b T) : (PParabolic.FunctionSpaces.Internal.Evolution.timeInverse hbt x).val = x := by
  have h := PParabolic.FunctionSpaces.Internal.Evolution.time_inverse_val hbt (⟨x, hx⟩ : PParabolic.FunctionSpaces.Evolution.Time b T)
  exact congrArg Subtype.val h

end PParabolic.FunctionSpaces.Internal.Evolution
end

section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology
namespace PParabolic.FunctionSpaces.Internal.Evolution
private theorem ae_interval_implication {b T : ℝ} {P : ℝ → Prop}
    (hP : ∀ᵐ t ∂PParabolic.FunctionSpaces.Internal.Evolution.intervalMeasure b T, P t) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Internal.Evolution.rayMeasure b, t ∈ Ioo b T → P t := by
  have hrestrict : (PParabolic.FunctionSpaces.Internal.Evolution.rayMeasure b).restrict (Ioo b T) = PParabolic.FunctionSpaces.Internal.Evolution.intervalMeasure b T := by
    dsimp [PParabolic.FunctionSpaces.Internal.Evolution.rayMeasure, PParabolic.FunctionSpaces.Internal.Evolution.intervalMeasure]
    exact Measure.restrict_restrict_of_subset (fun _ ht => ht.1)
  rw [← ae_restrict_iff' measurableSet_Ioo]
  rw [hrestrict]
  exact hP

end PParabolic.FunctionSpaces.Internal.Evolution
end

section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology
namespace PParabolic.FunctionSpaces.Internal.Evolution
private theorem interval_measure_le_ray (b T : ℝ) :
    PParabolic.FunctionSpaces.Internal.Evolution.intervalMeasure b T ≤ PParabolic.FunctionSpaces.Internal.Evolution.rayMeasure b := by
  dsimp [PParabolic.FunctionSpaces.Internal.Evolution.intervalMeasure, PParabolic.FunctionSpaces.Internal.Evolution.rayMeasure]
  exact Measure.restrict_mono (s := Ioo b T) (s' := Ioi b)
    (fun _ hx => hx.1) le_rfl

end PParabolic.FunctionSpaces.Internal.Evolution
end

section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology
namespace PParabolic.FunctionSpaces.Internal.Evolution
private theorem zeroExtension_memLp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : PParabolic.Exponent) (b T : ℝ)
    (u : Lp E r.q (PParabolic.FunctionSpaces.Internal.Evolution.intervalMeasure b T)) :
    MemLp ((Ioo b T).indicator (u : ℝ → E)) r.q (PParabolic.FunctionSpaces.Internal.Evolution.rayMeasure b) := by
  rw [memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet]
  have hrestrict : (PParabolic.FunctionSpaces.Internal.Evolution.rayMeasure b).restrict (Ioo b T) = PParabolic.FunctionSpaces.Internal.Evolution.intervalMeasure b T := by
    dsimp [PParabolic.FunctionSpaces.Internal.Evolution.rayMeasure, PParabolic.FunctionSpaces.Internal.Evolution.intervalMeasure]
    exact Measure.restrict_restrict_of_subset (fun _ hx => hx.1)
  rw [hrestrict]
  exact Lp.memLp u

end PParabolic.FunctionSpaces.Internal.Evolution
end

section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology
namespace PParabolic.FunctionSpaces.Internal.Evolution
private def zeroExtension
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : PParabolic.Exponent) (b T : ℝ) :
    Lp E r.q (PParabolic.FunctionSpaces.Internal.Evolution.intervalMeasure b T) →ₗᵢ[ℝ] Lp E r.q (PParabolic.FunctionSpaces.Internal.Evolution.rayMeasure b) := by
  let Z : Lp E r.q (PParabolic.FunctionSpaces.Internal.Evolution.intervalMeasure b T) → Lp E r.q (PParabolic.FunctionSpaces.Internal.Evolution.rayMeasure b) := fun u =>
    (PParabolic.FunctionSpaces.Internal.Evolution.zeroExtension_memLp r b T u).toLp ((Ioo b T).indicator (u : ℝ → E))
  refine
    { toLinearMap :=
        { toFun := Z
          map_add' := ?_
          map_smul' := ?_ }
      norm_map' := ?_ }
  · intro u v
    have hadd : ∀ᵐ t ∂PParabolic.FunctionSpaces.Internal.Evolution.intervalMeasure b T, (u + v) t = u t + v t := by
      filter_upwards [Lp.coeFn_add u v] with t ht
      exact ht
    have hadd' := PParabolic.FunctionSpaces.Internal.Evolution.ae_interval_implication hadd
    apply Lp.ext
    filter_upwards
      [MemLp.coeFn_toLp (PParabolic.FunctionSpaces.Internal.Evolution.zeroExtension_memLp r b T (u + v)),
        MemLp.coeFn_toLp (PParabolic.FunctionSpaces.Internal.Evolution.zeroExtension_memLp r b T u),
        MemLp.coeFn_toLp (PParabolic.FunctionSpaces.Internal.Evolution.zeroExtension_memLp r b T v), hadd',
        Lp.coeFn_add (Z u) (Z v)]
      with t hsum hu hv hadd hright
    calc
      Z (u + v) t = (Ioo b T).indicator (u + v) t := hsum
      _ = (Ioo b T).indicator u t + (Ioo b T).indicator v t := by
        by_cases ht : t ∈ Ioo b T
        · simpa [Set.indicator_of_mem ht] using hadd ht
        · simp [Set.indicator_of_notMem ht]
      _ = Z u t + Z v t := by rw [← hu, ← hv]
      _ = (Z u + Z v) t := hright.symm
  · intro c u
    have hsmul : ∀ᵐ t ∂PParabolic.FunctionSpaces.Internal.Evolution.intervalMeasure b T, (c • u) t = c • u t := by
      filter_upwards [Lp.coeFn_smul c u] with t ht
      exact ht
    have hsmul' := PParabolic.FunctionSpaces.Internal.Evolution.ae_interval_implication hsmul
    apply Lp.ext
    filter_upwards
      [MemLp.coeFn_toLp (PParabolic.FunctionSpaces.Internal.Evolution.zeroExtension_memLp r b T (c • u)),
        MemLp.coeFn_toLp (PParabolic.FunctionSpaces.Internal.Evolution.zeroExtension_memLp r b T u), hsmul',
        Lp.coeFn_smul c (Z u)]
      with t hsmul hu hcu hright
    calc
      Z (c • u) t = (Ioo b T).indicator (c • u) t := hsmul
      _ = c • (Ioo b T).indicator u t := by
        by_cases ht : t ∈ Ioo b T
        · simpa [Set.indicator_of_mem ht] using hcu ht
        · simp [Set.indicator_of_notMem ht]
      _ = c • Z u t := by rw [← hu]
      _ = (c • Z u) t := hright.symm
  · intro u
    change ‖(PParabolic.FunctionSpaces.Internal.Evolution.zeroExtension_memLp r b T u).toLp
      ((Ioo b T).indicator (u : ℝ → E))‖ = ‖u‖
    simp only [Lp.norm_def]
    rw [eLpNorm_congr_ae (MemLp.coeFn_toLp (PParabolic.FunctionSpaces.Internal.Evolution.zeroExtension_memLp r b T u))]
    rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioo.nullMeasurableSet]
    have hmeasure : (PParabolic.FunctionSpaces.Internal.Evolution.rayMeasure b).restrict (Ioo b T) = PParabolic.FunctionSpaces.Internal.Evolution.intervalMeasure b T := by
      dsimp [PParabolic.FunctionSpaces.Internal.Evolution.rayMeasure, PParabolic.FunctionSpaces.Internal.Evolution.intervalMeasure]
      exact Measure.restrict_restrict_of_subset (fun x (hx : x ∈ Ioo b T) => hx.1)
    rw [hmeasure]

end PParabolic.FunctionSpaces.Internal.Evolution
end

section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology
namespace PParabolic.FunctionSpaces.Internal.Evolution
private theorem zeroExtension_ae
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : PParabolic.Exponent) (b T : ℝ)
    (u : Lp E r.q (PParabolic.FunctionSpaces.Internal.Evolution.intervalMeasure b T)) :
    (PParabolic.FunctionSpaces.Internal.Evolution.zeroExtension r b T u : ℝ → E) =ᵐ[PParabolic.FunctionSpaces.Internal.Evolution.rayMeasure b]
      (Ioo b T).indicator u := by
  change (MemLp.toLp ((Ioo b T).indicator (u : ℝ → E))
    (PParabolic.FunctionSpaces.Internal.Evolution.zeroExtension_memLp r b T u) : ℝ → E) =ᵐ[PParabolic.FunctionSpaces.Internal.Evolution.rayMeasure b]
      (Ioo b T).indicator u
  exact MemLp.coeFn_toLp (PParabolic.FunctionSpaces.Internal.Evolution.zeroExtension_memLp r b T u)

end PParabolic.FunctionSpaces.Internal.Evolution
end

section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology
namespace PParabolic.FunctionSpaces.Internal.Evolution
/-- For `b < T`, construct the isometric reindexing, zero extension, and
contractive restriction maps for the given exponent. -/
theorem nonempty_rayIntervalTransport :
    ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (r : PParabolic.Exponent) (b T : ℝ), b < T → Nonempty (PParabolic.FunctionSpaces.Internal.Evolution.RayIntervalTransport E r b T) := by
  intro E _ _ r b T hbt
  let htime := PParabolic.FunctionSpaces.Internal.Evolution.time_value_measurePreserving b T
  let hback := PParabolic.FunctionSpaces.Internal.Evolution.time_inverse_measurePreserving hbt
  let A : Lp E r.q (PParabolic.FunctionSpaces.Internal.Evolution.intervalMeasure b T) →ₗᵢ[ℝ]
      Lp E r.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    Lp.compMeasurePreservingₗᵢ ℝ Subtype.val htime
  let B : Lp E r.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) →ₗᵢ[ℝ]
      Lp E r.q (PParabolic.FunctionSpaces.Internal.Evolution.intervalMeasure b T) :=
    Lp.compMeasurePreservingₗᵢ ℝ (PParabolic.FunctionSpaces.Internal.Evolution.timeInverse hbt) hback
  have hab : A.toLinearMap.comp B.toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro u
    apply Lp.ext
    have hA := Lp.coeFn_compMeasurePreserving (B u) htime
    have hB := htime.quasiMeasurePreserving.ae
      (Lp.coeFn_compMeasurePreserving u hback)
    filter_upwards [hA, hB] with t hA hB
    calc
      A (B u) t = B u t.val := hA
      _ = u (PParabolic.FunctionSpaces.Internal.Evolution.timeInverse hbt t.val) := hB
      _ = u t := by rw [PParabolic.FunctionSpaces.Internal.Evolution.time_inverse_val hbt t]
  have hba : B.toLinearMap.comp A.toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro u
    apply Lp.ext
    have hB := Lp.coeFn_compMeasurePreserving (A u) hback
    have hA := hback.quasiMeasurePreserving.ae
      (Lp.coeFn_compMeasurePreserving u htime)
    have hmem : ∀ᵐ t ∂PParabolic.FunctionSpaces.Internal.Evolution.intervalMeasure b T, t ∈ Ioo b T :=
      ae_restrict_mem measurableSet_Ioo
    filter_upwards [hB, hA, hmem] with t hB hA ht
    calc
      B (A u) t = A u (PParabolic.FunctionSpaces.Internal.Evolution.timeInverse hbt t) := hB
      _ = u ((PParabolic.FunctionSpaces.Internal.Evolution.timeInverse hbt t).val) := hA
      _ = u t := by rw [PParabolic.FunctionSpaces.Internal.Evolution.time_inverse_coe hbt ht]
  let Aeqv : Lp E r.q (PParabolic.FunctionSpaces.Internal.Evolution.intervalMeasure b T) ≃ₗᵢ[ℝ]
      Lp E r.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    LinearIsometryEquiv.ofLinearIsometry A B hab hba
  let hinterval := PParabolic.FunctionSpaces.Internal.Evolution.interval_measure_le_ray b T
  let R : Lp E r.q (PParabolic.FunctionSpaces.Internal.Evolution.rayMeasure b) →L[ℝ] Lp E r.q (PParabolic.FunctionSpaces.Internal.Evolution.intervalMeasure b T) :=
    Lp.LpToLpOfMeasureLeSMul (E := E) (p := r.q) (μ := PParabolic.FunctionSpaces.Internal.Evolution.intervalMeasure b T)
      (ν := PParabolic.FunctionSpaces.Internal.Evolution.rayMeasure b) (c := 1) ENNReal.one_ne_top (by simpa using hinterval)
  refine ⟨{
    reindex := Aeqv
    extension := PParabolic.FunctionSpaces.Internal.Evolution.zeroExtension r b T
    restriction := R
    reindex_ae := ?_
    extension_ae := ?_
    restriction_ae := ?_
    restriction_norm := ?_
    left_inverse := ?_ }⟩
  · intro u
    have hAeqv : (Aeqv : Lp E r.q (PParabolic.FunctionSpaces.Internal.Evolution.intervalMeasure b T) →
        Lp E r.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) = A := by
      dsimp [Aeqv]
      exact LinearIsometryEquiv.coe_ofLinearIsometry A B.toLinearMap hab hba
    rw [hAeqv]
    exact Lp.coeFn_compMeasurePreserving u htime
  · intro u
    exact PParabolic.FunctionSpaces.Internal.Evolution.zeroExtension_ae r b T u
  · intro u
    exact Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top
      (by simpa using hinterval) u
  · have hnorm := Lp.norm_LpToLpOfMeasureLeSMul_le (E := E) (p := r.q)
      (μ := PParabolic.FunctionSpaces.Internal.Evolution.intervalMeasure b T) (ν := PParabolic.FunctionSpaces.Internal.Evolution.rayMeasure b) (c := 1)
      ENNReal.one_ne_top (by simpa using hinterval)
    simpa using hnorm
  · intro u
    apply Lp.ext
    have hrestriction := Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top
      (by simpa using hinterval) (PParabolic.FunctionSpaces.Internal.Evolution.zeroExtension r b T u)
    have hextension := ae_mono hinterval (PParabolic.FunctionSpaces.Internal.Evolution.zeroExtension_ae r b T u)
    have hmem : ∀ᵐ t ∂PParabolic.FunctionSpaces.Internal.Evolution.intervalMeasure b T, t ∈ Ioo b T := by
      exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [hrestriction, hextension, hmem] with t hR hZ ht
    rw [hR, hZ, Set.indicator_of_mem ht]

end PParabolic.FunctionSpaces.Internal.Evolution
end
end
