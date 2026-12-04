/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.RotheTracesBase
public import PParabolic.Existence.Rothe.Legacy.SmoothObstacleAdmissibility
import PParabolic.Existence.Rothe.RotheSourceTimeTransport
import PParabolic.Existence.Rothe.Legacy.EulerScheme
public import PParabolic.Equation.Weak.Basic.Adapters
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Obstacle
open MeasureTheory Wiener.Evolution Filter Set
open scoped ENNReal Topology
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTransportTimeSubtype_interior_ae {T : ℝ} :
    ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time 0 T ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T, t.val ∈ Ioo (0 : ℝ) T := by
  have hsource : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure T, t ∈ Ioo (0 : ℝ) T :=
    self_mem_ae_restrict measurableSet_Ioo
  exact (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeSubtypeMeasurePreserving T).quasiMeasurePreserving.ae hsource

noncomputable def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceTimeLiftLp {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (T : ℝ) :
    Lp E q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) → Lp E q (PParabolic.FunctionSpaces.timeMeasure T) := by
  intro g
  let ext : ℝ → E := fun t => if ht : t ∈ Ioo (0 : ℝ) T then
    g (⟨t, ht⟩ : PParabolic.FunctionSpaces.Evolution.Time 0 T) else 0
  have hae : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => ext t.1) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T] fun t => g t := by
    filter_upwards [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTransportTimeSubtype_interior_ae (T := T)] with t ht
    change (if h : t.val ∈ Ioo (0 : ℝ) T then
      g (⟨t.val, h⟩ : PParabolic.FunctionSpaces.Evolution.Time 0 T) else 0) = g t
    rw [dif_pos ht]
  have htime : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => ext t.1) q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) :=
    (memLp_congr_ae hae).mpr (Lp.memLp g)
  exact (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mp htime).toLp ext

private theorem rotheMainSourceRestrictionLp_toLp {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {T : ℝ} {f : ℝ → E}
    (hf : MemLp f q (PParabolic.FunctionSpaces.timeMeasure T)) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeRestrictionLp q T (hf.toLp f) =
      (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mpr hf).toLp
        (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => f t.val) := by
  apply Lp.ext
  have hmap := Lp.coeFn_compMeasurePreserving (hf.toLp f)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeSubtypeMeasurePreserving T)
  have hrep := (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeSubtypeMeasurePreserving T).quasiMeasurePreserving.ae hf.coeFn_toLp
  filter_upwards [hmap, hrep,
    (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mpr hf).coeFn_toLp] with t hm hr ht
  change (Lp.compMeasurePreserving (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeSubtypeMeasurePreserving T) (hf.toLp f)) t = _ at hm
  have hm' : (Lp.compMeasurePreserving (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeSubtypeMeasurePreserving T) (hf.toLp f)) t = (hf.toLp f) t.val := hm
  exact hm'.trans (hr.trans ht.symm)

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceTimeLiftLp_restrict {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (T : ℝ)
    (g : Lp E q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeRestrictionLp q T (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceTimeLiftLp q T g) = g := by
  let ext : ℝ → E := fun t => if ht : t ∈ Ioo (0 : ℝ) T then
    g (⟨t, ht⟩ : PParabolic.FunctionSpaces.Evolution.Time 0 T) else 0
  have hae : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => ext t.1) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T] fun t => g t := by
    filter_upwards [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTransportTimeSubtype_interior_ae (T := T)] with t ht
    change (if h : t.val ∈ Ioo (0 : ℝ) T then
      g (⟨t.val, h⟩ : PParabolic.FunctionSpaces.Evolution.Time 0 T) else 0) = g t
    rw [dif_pos ht]
  have htime : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => ext t.1) q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) :=
    (memLp_congr_ae hae).mpr (Lp.memLp g)
  have hsource : MemLp ext q (PParabolic.FunctionSpaces.timeMeasure T) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mp htime
  change PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeRestrictionLp q T (hsource.toLp ext) = g
  rw [Wiener.Resolutivity.Obstacle.rotheMainSourceRestrictionLp_toLp hsource]
  apply Lp.ext
  filter_upwards [htime.coeFn_toLp, hae] with t hrep ht
  exact hrep.trans ht


/-- Restricting to the open-time subtype is an isometric identification of the source spaces. -/
private noncomputable def rotheTimeRestrictionEquiv {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (T : ℝ) :
    Lp E q (PParabolic.FunctionSpaces.timeMeasure T) ≃ₗᵢ[ℝ] Lp E q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) :=
  LinearIsometryEquiv.ofSurjective
    (Lp.compMeasurePreservingₗᵢ ℝ Subtype.val (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeSubtypeMeasurePreserving T))
    (fun g => ⟨PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceTimeLiftLp q T g, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceTimeLiftLp_restrict q T g⟩)

private theorem rotheTimeRestrictionEquiv_apply {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (T : ℝ) (f : Lp E q (PParabolic.FunctionSpaces.timeMeasure T)) :
    rotheTimeRestrictionEquiv q T f = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeRestrictionLp q T f := rfl

/-- The inverse isometry is the unique source-time lift of the given class. -/
private theorem rotheTimeRestrictionEquiv_symm_eq_lift {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (T : ℝ) (g : Lp E q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) :
    (rotheTimeRestrictionEquiv q T).symm g = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceTimeLiftLp q T g := by
  apply (rotheTimeRestrictionEquiv q T).injective
  exact ((rotheTimeRestrictionEquiv q T).apply_symm_apply g).trans
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceTimeLiftLp_restrict q T g).symm

/-- Source-time restriction is injective on Bochner classes. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceTimeRestrictionLp_injective {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (T : ℝ) :
    Function.Injective (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeRestrictionLp (E := E) q T) :=
  (Lp.compMeasurePreservingₗᵢ (E := E) (p := q) ℝ Subtype.val (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeSubtypeMeasurePreserving T)).injective

/-- The fixed source-time lift is norm-continuous. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceTimeLiftLp_continuous {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (T : ℝ) :
    Continuous (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceTimeLiftLp (E := E) q T) := by
  have heq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceTimeLiftLp (E := E) q T = (Wiener.Resolutivity.Obstacle.rotheTimeRestrictionEquiv q T).symm := by
    funext g
    exact (Wiener.Resolutivity.Obstacle.rotheTimeRestrictionEquiv_symm_eq_lift q T g).symm
  exact (congrArg (fun g : Lp E q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) → Lp E q (PParabolic.FunctionSpaces.timeMeasure T) => Continuous g) heq).mpr (Wiener.Resolutivity.Obstacle.rotheTimeRestrictionEquiv q T).symm.continuous

/-- The fixed source-time restriction is norm-continuous. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceTimeRestrictionLp_continuous {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (T : ℝ) :
    Continuous (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeRestrictionLp (E := E) q T) :=
  (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeRestrictionLp (E := E) q T).continuous

/-- Restriction preserves the sum of the given source classes. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceTimeRestrictionLp_add {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (T : ℝ) (f g : Lp E q (PParabolic.FunctionSpaces.timeMeasure T)) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeRestrictionLp (E := E) q T (f+g) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeRestrictionLp (E := E) q T f+PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeRestrictionLp (E := E) q T g :=
  (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeRestrictionLp (E := E) q T).map_add f g

/-- The lift represents the given open-time Bochner class almost everywhere. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceTimeLiftLp_ae {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (T : ℝ) (g : Lp E q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) :
    (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceTimeLiftLp q T g).1 t.val) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T] g.1 := by
  have hr := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceTimeLiftLp_restrict q T g
  have hrep := Lp.coeFn_compMeasurePreserving (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceTimeLiftLp q T g)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeSubtypeMeasurePreserving T)
  filter_upwards [hrep] with t ht
  exact ht.symm.trans (congrArg (fun z : Lp E q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) => z.1 t) hr)

/-- A literal cell integral is unchanged by the source-time identification. -/
private theorem rothe_source_cell_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : ℝ} (a b : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T) (f : ℝ → E) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, f t.val ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure a b) =
      ∫ t in Ioc a.val b.val, f t ∂PParabolic.FunctionSpaces.timeMeasure T := by
  change (∫ t in PParabolic.FunctionSpaces.Internal.Evolution.timeSlice a b, f t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) = _
  rw [← integral_indicator (PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_timeSlice a b)]
  have hfun : (PParabolic.FunctionSpaces.Internal.Evolution.timeSlice a b).indicator (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => f t.val) =
      fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => (Ioc a.val b.val).indicator f t.val := by
    funext t
    exact Set.indicator_comp_right (s := Ioc a.val b.val) (g := f)
      (x := t) (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ)
  rw [hfun]
  have h := (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeSubtypeMeasurePreserving T).integral_comp
    (MeasurableEmbedding.subtype_coe measurableSet_Ioo) ((Ioc a.val b.val).indicator f)
  exact h.trans (integral_indicator measurableSet_Ioc)



/-- A Bochner cell mean respects the fixed source-time representative on that cell. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_timeAverage_source_cell {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    (k : Fin N) (f : PParabolic.FunctionSpaces.Evolution.Time 0 T → E) (g : ℝ → E)
    (hfg : f =ᵐ[PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.castSucc)
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.succ)] fun t => g t.val) :
    PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hT hN f k =
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep 0 T N)⁻¹ • ∫ t in Ioc (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.castSucc).val
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.succ).val, g t ∂PParabolic.FunctionSpaces.timeMeasure T := by
  unfold PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage
  apply congrArg ((PParabolic.FunctionSpaces.Internal.Evolution.uniformStep 0 T N)⁻¹ • ·)
  exact (integral_congr_ae hfg).trans (Wiener.Resolutivity.Obstacle.rothe_source_cell_integral _ _ g)

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTransportGraphAdd {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup d.V := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedAddCommGroup d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTransportGraphSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ d.V := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedSpace d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTransportDualAdd {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTransportDualSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d

/-- Transport the given derivative identity back to the original source-time classes. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_subtype_derivative_to_source {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u : d.X) (f : d.XStar)
    (us : Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T))
    (fs : Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T))
    (hu : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => u.1 t.1) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] fun t => us.1 t)
    (hf : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => f.1 t.1) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] fun t => fs.1 t)
    (hder : ∀ (v : d.V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo 0 d.T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, fs.1 t v * φ t.1 ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, inner ℝ
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (us.1 t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) * deriv φ t.1
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.c3EvolutionDerivativeIdentity d u f := by
  have h := PParabolic.Existence.Internal.Existence.Rothe.rothe_subtype_derivative_to_source
    (↑d : PParabolic.RotheData n p) u f us fs hu hf hder
  intro v φ hφ hc hs
  exact h v φ hφ hc hs

end Wiener.Resolutivity.Obstacle
end
