/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Annular.Energy
public import PParabolic.Regularity.Singular.Normalized.OriginalData
public import PParabolic.Regularity.Singular.Mass.JointFlux
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletDensity
import PParabolic.Regularity.Singular.Mass.Cutoffs
namespace Wiener
end Wiener
namespace Wiener.Reception
end Wiener.Reception
namespace Wiener.Reception.Singular
end Wiener.Reception.Singular


/-! Fixed physical cutoffs for the singular source reception test. -/

public section
open Wiener Wiener.LocalEnergy MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff
noncomputable section
namespace Wiener.Reception.Singular
open Evolution

theorem _root_.PParabolic.Regularity.Internal.Reception.Singular.exists_flux_cutoffs (n : ℕ) :
∃ (φ : PParabolic.Space n → ℝ) (ζ : ℝ → ℝ) (Kx Kt : ℝ),
    0 < Kx ∧ 0 < Kt ∧
    ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ PParabolic.euclideanBall (7/4) ∧
    (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
    (∀ x, PParabolic.spatialLength x ≤ (5/4:ℝ) → φ x = 1) ∧
    (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient φ x‖ ≤ Kx) ∧
    (∀ x, PParabolic.FunctionSpaces.smoothSpatialGradient φ x ≠ 0 → x ∈ PParabolic.Regularity.Internal.LocalEnergy.Annular.innerAnnulus n) ∧
    ContDiff ℝ ∞ ζ ∧ HasCompactSupport ζ ∧ tsupport ζ ⊆ Ioo (-9/2) (-13/8) ∧
    (∀ t, 0 ≤ ζ t ∧ ζ t ≤ 1) ∧
    (∀ t ∈ Icc (-33/8:ℝ) (-15/8), ζ t = 1) ∧
    (∀ t, |deriv ζ t| ≤ Kt) ∧
    (∀ t, deriv ζ t ≠ 0 → t ∈ Ioo (-9/2:ℝ) (-17/4) ∪ Ioo (-7/4:ℝ) (-13/8)) := by
  have hlen := PParabolic.Regularity.LocalEnergy.Annular.continuous_spatialLength n
  have hcompact : IsCompact {x : PParabolic.Space n | PParabolic.spatialLength x ≤ (5/4:ℝ)} :=
    Metric.isCompact_of_isClosed_isBounded
      (isClosed_Iic.preimage hlen)
      ((PParabolic.Analysis.isBounded_euclideanBall (n := n) 2).subset fun x hx => by
        change PParabolic.spatialLength x < 2
        linarith only [show PParabolic.spatialLength x ≤ (5/4:ℝ) from hx])
  obtain ⟨φ,hφ,hcφ,hsφ,hφ01,hφ1⟩ := PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hcompact
    (PParabolic.Analysis.isOpen_euclideanBall (7/4)) (fun x hx => by
      change PParabolic.spatialLength x < 7/4
      linarith only [show PParabolic.spatialLength x ≤ (5/4:ℝ) from hx])
  obtain ⟨ζ,hζ,hcζ,hsζ,hζ01,hζ1⟩ := PParabolic.Analysis.Internal.exists_smooth_compact_cutoff
    (K := Icc (-17/4:ℝ) (-7/4)) (U := Ioo (-9/2:ℝ) (-13/8)) isCompact_Icc
    isOpen_Ioo (by intro t ht; constructor <;> linarith only [ht.1,ht.2])
  obtain ⟨Kφ,hKφ⟩ :=
    (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient (hφ.of_le (by norm_num))).norm.bddAbove_range_of_hasCompactSupport
      (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.hasCompactSupport_spatialGradient hcφ).norm
  obtain ⟨Kζ,hKζ⟩ := (hζ.continuous_deriv (by norm_num)).norm.bddAbove_range_of_hasCompactSupport
    hcζ.deriv.norm
  have hKφ0 : 0 ≤ Kφ := (norm_nonneg _).trans (hKφ (mem_range_self 0))
  have hKζ0 : 0 ≤ Kζ := (norm_nonneg _).trans (hKζ (mem_range_self 0))
  refine ⟨φ,ζ,Kφ+1,Kζ+1,by linarith only [hKφ0],by linarith only [hKζ0],
    hφ,hcφ,hsφ,hφ01,?_,?_,?_,hζ,hcζ,hsζ,hζ01,?_,?_,?_⟩
  · intro x hx
    exact hφ1.self_of_nhdsSet x hx
  · intro x
    exact (hKφ (mem_range_self x)).trans (le_add_of_nonneg_right zero_le_one)
  · intro x hne
    constructor
    · by_contra hle
      apply hne
      apply PParabolic.Regularity.Internal.LocalEnergy.Singular.smoothSpatialGradient_eq_zero_of_eventually_const
      apply eventually_nhdsSet_iff_forall.mp hφ1
      exact not_lt.mp hle
    · have hs : x ∈ tsupport φ := by
        by_contra hout
        apply hne
        apply PiLp.ext
        intro i
        change fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i) = 0
        exact image_eq_zero_of_notMem_tsupport (f := fun y => fderiv ℝ φ y (PParabolic.FunctionSpaces.Internal.basisVec i))
          (fun hm => hout (tsupport_fderiv_apply_subset ℝ (PParabolic.FunctionSpaces.Internal.basisVec i) hm))
      exact hsφ hs
  · intro t ht
    apply hζ1.self_of_nhdsSet
    constructor <;> linarith only [ht.1,ht.2]
  · intro t
    exact (hKζ (mem_range_self t)).trans (le_add_of_nonneg_right zero_le_one)
  · intro t hne
    have hs : t ∈ tsupport ζ := tsupport_deriv_subset (subset_tsupport (deriv ζ) hne)
    have hout := hsζ hs
    have hn : t ∉ Icc (-17/4:ℝ) (-7/4) := by
      intro ht
      apply hne
      have he : ζ =ᶠ[𝓝 t] fun _ => (1:ℝ) :=
        eventually_nhdsSet_iff_forall.mp hζ1 t ht
      exact he.deriv_eq.trans (deriv_const t 1)
    rcases lt_or_ge t (-17/4:ℝ) with hlo | hlo
    · exact Or.inl ⟨hout.1,hlo⟩
    · exact Or.inr ⟨lt_of_not_ge (fun hhi => hn ⟨hlo,hhi⟩),hout.2⟩
end Wiener.Reception.Singular
