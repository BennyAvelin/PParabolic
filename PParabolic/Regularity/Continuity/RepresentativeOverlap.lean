/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.Euclidean
import PParabolic.Dirichlet.Comparison.ContinuousDirichlet.PoissonConstruction
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Agreement and bounds for continuous representatives of one a.e. function. -/

public section
open MeasureTheory Set
open scoped Topology

namespace PParabolic.Regularity.Internal

private theorem eqOn_inter_of_ae_eq
    {n : ℕ}
    (Oi Oj : Set (PParabolic.Space n × ℝ))
    (U Vi Vj : PParabolic.Space n × ℝ → ℝ)
    (hOi : IsOpen Oi) (hOj : IsOpen Oj)
    (hVi : ContinuousOn Vi Oi) (hVj : ContinuousOn Vj Oj)
    (hViU : Vi =ᵐ[volume.restrict Oi] U)
    (hVjU : Vj =ᵐ[volume.restrict Oj] U) :
    EqOn Vi Vj (Oi ∩ Oj) := by
  have hViU' : Vi =ᵐ[volume.restrict (Oi ∩ Oj)] U :=
    ae_restrict_of_ae_restrict_of_subset inter_subset_left hViU
  have hVjU' : Vj =ᵐ[volume.restrict (Oi ∩ Oj)] U :=
    ae_restrict_of_ae_restrict_of_subset inter_subset_right hVjU
  exact Measure.eqOn_open_of_ae_eq (hViU'.trans hVjU'.symm)
    (hOi.inter hOj) (hVi.mono inter_subset_left) (hVj.mono inter_subset_right)

private theorem bounds_of_ae_bounds
    {n : ℕ}
    (O : Set (PParabolic.Space n × ℝ))
    (U V : PParabolic.Space n × ℝ → ℝ) (a b : ℝ)
    (hO : IsOpen O) (hV : ContinuousOn V O)
    (hVU : V =ᵐ[volume.restrict O] U)
    (hbound : ∀ᵐ z ∂volume.restrict O, a ≤ U z ∧ U z ≤ b) :
    ∀ z ∈ O, a ≤ V z ∧ V z ≤ b := by
  have hlow : (fun _ : PParabolic.Space n × ℝ => a) ≤ᵐ[volume.restrict O] V := by
    filter_upwards [hVU, hbound] with z hVU hz
    rw [hVU]
    exact hz.1
  have hupp : V ≤ᵐ[volume.restrict O] fun _ => b := by
    filter_upwards [hVU, hbound] with z hVU hz
    rw [hVU]
    exact hz.2
  intro z hz
  constructor
  · simpa using PParabolic.Dirichlet.Internal.Comparison.continuous_ae_order_on_open_spacetime O hO (fun _ => a) V continuousOn_const hV hlow z hz
  · simpa using PParabolic.Dirichlet.Internal.Comparison.continuous_ae_order_on_open_spacetime O hO V (fun _ => b) hV continuousOn_const hupp z hz

private theorem eqOn_zero_of_ae_eq_zero_on_open
    {n : ℕ}
    (O : Set (PParabolic.Space n × ℝ))
    (U V : PParabolic.Space n × ℝ → ℝ) (s : ℝ)
    (hO : IsOpen O)
    (hV : ContinuousOn V O)
    (hVU : V =ᵐ[volume.restrict O] U)
    (hUzero : U =ᵐ[volume.restrict (O ∩ (Set.univ ×ˢ Set.Iio s))]
      fun _ => (0 : ℝ)) :
    EqOn V (fun _ => (0 : ℝ)) (O ∩ (Set.univ ×ˢ Set.Iio s)) := by
  have hP : IsOpen (O ∩ (Set.univ ×ˢ Set.Iio s)) :=
    hO.inter (isOpen_univ.prod isOpen_Iio)
  have hVP : V =ᵐ[volume.restrict (O ∩ (Set.univ ×ˢ Set.Iio s))] U :=
    ae_restrict_of_ae_restrict_of_subset inter_subset_left hVU
  exact Measure.eqOn_open_of_ae_eq (hVP.trans hUzero) hP
    (hV.mono inter_subset_left) continuousOn_const

/-- ((manuscript, `full:degenerate-continuity`) and ` 360-364, 382, 394-398`). Supplied continuous
representatives of one a.e. function agree pointwise on open overlaps. On an open domain, a
supplied closed-interval a.e. bound transfers to the same representative pointwise; the same
principle gives pointwise zero on any open past subset. The theorem is independent of the PDE
and preserves the supplied representatives.
-/
theorem eqOn_overlap_and_bounds_of_continuous_representatives {n : ℕ} :
    (∀ (Oi Oj : Set (PParabolic.Space n × ℝ))
        (U Vi Vj : PParabolic.Space n × ℝ → ℝ),
      IsOpen Oi → IsOpen Oj →
      ContinuousOn Vi Oi → ContinuousOn Vj Oj →
      Vi =ᵐ[volume.restrict Oi] U →
      Vj =ᵐ[volume.restrict Oj] U →
      EqOn Vi Vj (Oi ∩ Oj)) ∧
    (∀ (O : Set (PParabolic.Space n × ℝ))
        (U V : PParabolic.Space n × ℝ → ℝ) (a b : ℝ),
      IsOpen O → ContinuousOn V O →
      V =ᵐ[volume.restrict O] U →
      (∀ᵐ z ∂volume.restrict O, a ≤ U z ∧ U z ≤ b) →
      ∀ z ∈ O, a ≤ V z ∧ V z ≤ b) ∧
    (∀ (O : Set (PParabolic.Space n × ℝ))
        (U V : PParabolic.Space n × ℝ → ℝ) (s : ℝ),
      IsOpen O → ContinuousOn V O →
      V =ᵐ[volume.restrict O] U →
      U =ᵐ[volume.restrict (O ∩ (Set.univ ×ˢ Set.Iio s))]
        (fun _ => (0 : ℝ)) →
      EqOn V (fun _ => (0 : ℝ)) (O ∩ (Set.univ ×ˢ Set.Iio s))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro Oi Oj U Vi Vj hOi hOj hVi hVj hViU hVjU
    exact eqOn_inter_of_ae_eq Oi Oj U Vi Vj hOi hOj hVi hVj hViU hVjU
  · intro O U V a b hO hV hVU hbound
    exact bounds_of_ae_bounds O U V a b hO hV hVU hbound
  · intro O U V s hO hV hVU hUzero
    exact eqOn_zero_of_ae_eq_zero_on_open O U V s hO hV hVU hUzero

end PParabolic.Regularity.Internal
