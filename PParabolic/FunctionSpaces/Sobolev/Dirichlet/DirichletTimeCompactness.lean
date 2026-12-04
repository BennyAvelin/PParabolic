/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.API.ExponentGuards

public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletProjectionResidual
public import PParabolic.FunctionSpaces.TimeDependent.FiniteDimensionalTimeCompactness
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Topology.Sequences
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
namespace Wiener
end Wiener
namespace Wiener.DirichletSpace
end Wiener.DirichletSpace
namespace Wiener.Evolution
end Wiener.Evolution


/-! Whole-time compactness of the original H-valued Lp classes. One measurable
family is projected into actual finite orthogonal spans, and the source integral
V budget controls the uniform error. No projection compactness or error estimate
is a premise. This criterion does not include the full evolution theorem or its
Euler modulus. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace Wiener.Evolution

private theorem totallyBounded_range_of_uniform_approximation
    {X I : Type*} [PseudoMetricSpace X] (f : I → X) (g : ℕ → I → X)
    (hg : ∀ m, TotallyBounded (range (g m)))
    (herror : ∀ ε : ℝ, 0 < ε → ∃ m, ∀ j, dist (f j) (g m j) < ε) :
    TotallyBounded (range f) := by
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  obtain ⟨m, hm⟩ := herror (ε / 2) (by positivity)
  obtain ⟨s, hs, hcover⟩ := Metric.totallyBounded_iff.mp (hg m) (ε / 2) (by positivity)
  refine ⟨s, hs, ?_⟩
  rintro y ⟨j, rfl⟩
  have hc := hcover (mem_range_self j)
  simp only [mem_iUnion, Metric.mem_ball] at hc ⊢
  obtain ⟨a, ha, hdist⟩ := hc
  exact ⟨a, ha, (dist_triangle (f j) (g m j) a).trans_lt
    (by linarith only [hm j, hdist])⟩

private theorem lp_distance_rpow_eq_integral
    {E α : Type*} [NormedAddCommGroup E] [MeasurableSpace α] {μ : Measure α}
    (p : PParabolic.Exponent) {f g : α → E} (hf : MemLp f p.q μ) (hg : MemLp g p.q μ) :
    dist (hf.toLp f) (hg.toLp g) ^ p.val = ∫ t, ‖f t - g t‖ ^ p.val ∂μ := by
  have hq0 : p.q ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr p.pos
  have hqtop : p.q ≠ ∞ := ENNReal.ofReal_ne_top
  rw [dist_eq_norm, ← MemLp.toLp_sub hf hg, Lp.norm_toLp,
    toReal_eLpNorm (hf.sub hg).aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal hq0 hqtop (hf.sub hg).aestronglyMeasurable,
    p.q_toReal]
  exact Real.rpow_inv_rpow
    (integral_nonneg fun t => Real.rpow_nonneg (norm_nonneg _) _) p.pos.ne'

/-- Fixed finite orthogonal projections of the original family are totally
bounded in the original H-valued Lp space. The finite-dimensional Lp criterion
is applied in the subtype and then lifted by `compLpL`. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.totallyBounded_range_projected_timeLp
    {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (E : Submodule ℝ H) [FiniteDimensional ℝ E]
    {b T : ℝ} (p : PParabolic.Exponent) (hbt : b < T)
    (f : I → PParabolic.FunctionSpaces.Evolution.Time b T → H) {K : ℝ}
    (hm : ∀ j, AEStronglyMeasurable (f j) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hb : ∀ j t, ‖f j t‖ ≤ K)
    (htrans : ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ ρ : ℝ, ∀ hρ : 0 < ρ, ρ < min δ (T - b) → ∀ j,
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time b (T - ρ), ‖f j (PParabolic.FunctionSpaces.Evolution.timeShift hρ.le t) - f j (PParabolic.FunctionSpaces.Evolution.timeRestrict hρ.le t)‖
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T - ρ)) ≤ η) :
    TotallyBounded (range fun j =>
      (PParabolic.FunctionSpaces.Evolution.memLp_time_of_bound (E.starProjection.continuous.comp_aestronglyMeasurable (hm j))
        (fun t => (E.norm_starProjection_apply_le (f j t)).trans (hb j t)) p.q).toLp
          (fun t => E.starProjection (f j t))) := by
  let g : I → PParabolic.FunctionSpaces.Evolution.Time b T → E := fun j t => E.orthogonalProjectionOnto (f j t)
  have hgm (j : I) : AEStronglyMeasurable (g j) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    E.orthogonalProjectionOnto.continuous.comp_aestronglyMeasurable (hm j)
  have hgb (j : I) (t : PParabolic.FunctionSpaces.Evolution.Time b T) : ‖g j t‖ ≤ K :=
    (E.norm_orthogonalProjectionOnto_apply_le (f j t)).trans (hb j t)
  have hgt : ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ ρ : ℝ, ∀ hρ : 0 < ρ, ρ < min δ (T - b) → ∀ j,
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time b (T - ρ), ‖g j (PParabolic.FunctionSpaces.Evolution.timeShift hρ.le t) - g j (PParabolic.FunctionSpaces.Evolution.timeRestrict hρ.le t)‖
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T - ρ)) ≤ η := by
    intro η hη
    obtain ⟨δ, hδ, hd⟩ := htrans η hη
    refine ⟨δ, hδ, fun ρ hρ hr j => ?_⟩
    have hfi := (PParabolic.FunctionSpaces.Evolution.memLp_time_of_bound (hm j) (hb j) p.q).integrable
      (inferInstance : Fact (1 ≤ p.q)).out
    have hgi := (PParabolic.FunctionSpaces.Evolution.memLp_time_of_bound (hgm j) (hgb j) p.q).integrable
      (inferInstance : Fact (1 ≤ p.q)).out
    apply le_trans (integral_mono
      (PParabolic.FunctionSpaces.Internal.Evolution.integrable_timeShift_sub_timeRestrict hgi hρ.le).norm
      (PParabolic.FunctionSpaces.Internal.Evolution.integrable_timeShift_sub_timeRestrict hfi hρ.le).norm ?_) (hd ρ hρ hr j)
    intro t
    change ‖E.orthogonalProjectionOnto (f j (PParabolic.FunctionSpaces.Evolution.timeShift hρ.le t)) -
      E.orthogonalProjectionOnto (f j (PParabolic.FunctionSpaces.Evolution.timeRestrict hρ.le t))‖ ≤ _
    rw [← map_sub]
    exact E.norm_orthogonalProjectionOnto_apply_le _
  have hcompact := PParabolic.FunctionSpaces.Internal.Evolution.totallyBounded_range_timeLp_of_translation p hbt g hgm hgb hgt
  have hi := hcompact.image (E.subtypeL.compLpL p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).uniformContinuous
  apply hi.subset
  rintro y ⟨j, rfl⟩
  refine ⟨(PParabolic.FunctionSpaces.Evolution.memLp_time_of_bound (hgm j) (hgb j) p.q).toLp (g j), mem_range_self j, ?_⟩
  apply Lp.ext
  filter_upwards [E.subtypeL.coeFn_compLpL
    ((PParabolic.FunctionSpaces.Evolution.memLp_time_of_bound (hgm j) (hgb j) p.q).toLp (g j)),
    (PParabolic.FunctionSpaces.Evolution.memLp_time_of_bound (hgm j) (hgb j) p.q).coeFn_toLp,
    (PParabolic.FunctionSpaces.Evolution.memLp_time_of_bound (E.starProjection.continuous.comp_aestronglyMeasurable (hm j))
      (fun t => (E.norm_starProjection_apply_le (f j t)).trans (hb j t)) p.q).coeFn_toLp]
    with t h1 h2 h3
  rw [h1, h2, h3]
  rfl

/-- A strong limit of the original bounded profiles inherits their essential
bound. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.ae_norm_le_of_tendsto_timeLp
    {H : Type*} [NormedAddCommGroup H] {b T : ℝ} (p : PParabolic.Exponent)
    (f : ℕ → PParabolic.FunctionSpaces.Evolution.Time b T → H) {K : ℝ}
    (hm : ∀ j, AEStronglyMeasurable (f j) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hb : ∀ j t, ‖f j t‖ ≤ K)
    (u : Lp H p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hlim : Tendsto (fun j => (PParabolic.FunctionSpaces.Evolution.memLp_time_of_bound (hm j) (hb j) p.q).toLp (f j))
      atTop (𝓝 u)) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ‖u t‖ ≤ K := by
  obtain ⟨φ, _, hφ⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  have hbound (j : ℕ) : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ‖((PParabolic.FunctionSpaces.Evolution.memLp_time_of_bound (hm j) (hb j) p.q).toLp (f j)) t‖ ≤ K := by
    filter_upwards [(PParabolic.FunctionSpaces.Evolution.memLp_time_of_bound (hm j) (hb j) p.q).coeFn_toLp] with t ht
    rw [ht]
    exact hb j t
  filter_upwards [hφ, ae_all_iff.mpr hbound] with t ht hbt
  exact le_of_tendsto ht.norm (Eventually.of_forall fun j => hbt (φ j))

end Wiener.Evolution

namespace Wiener.DirichletSpace

open Wiener.Evolution

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}

/-- The source V budget and H translation modulus give total boundedness of
the ORIGINAL H-valued Lp classes. Both budgets may vanish; the full strict
source exponent range and arbitrary open bounded D are retained. -/
theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.totallyBounded_range_timeLp
    (hp : PParabolic.IsEnergyExponent n p) (hbt : b < T)
    (z : ℕ → PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hz : ∀ j, MemLp (z j) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (A : ℝ) (hA : ∀ j, (∫ t, ‖z j t‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ A)
    (f : ℕ → PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.ValueLp D) {K : ℝ}
    (hm : ∀ j, AEStronglyMeasurable (f j) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hbound : ∀ j t, ‖f j t‖ ≤ K)
    (hJ : ∀ j, (fun t => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap hp (z j t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T] f j)
    (htrans : ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ ρ : ℝ, ∀ hρ : 0 < ρ, ρ < min δ (T - b) → ∀ j,
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time b (T - ρ), ‖f j (PParabolic.FunctionSpaces.Evolution.timeShift hρ.le t) - f j (PParabolic.FunctionSpaces.Evolution.timeRestrict hρ.le t)‖
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T - ρ)) ≤ η) :
    TotallyBounded (range fun j => (PParabolic.FunctionSpaces.Evolution.memLp_time_of_bound (hm j) (hbound j) p.q).toLp (f j)) := by
  let J : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb →L[ℝ] PParabolic.FunctionSpaces.ValueLp D := PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap hp
  obtain ⟨ξ, _, _, _, _, _, _, _, _, _, _, _, _, hfamily⟩ :=
    PParabolic.FunctionSpaces.DirichletSpace.exists_finite_value_projections_with_residual hp
  let P := PParabolic.Analysis.finiteRangeProjection J ξ
  have hpm (m j : ℕ) : AEStronglyMeasurable (fun t => P m (f j t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    (P m).continuous.comp_aestronglyMeasurable (hm j)
  have hpb (m j : ℕ) (t : PParabolic.FunctionSpaces.Evolution.Time b T) : ‖P m (f j t)‖ ≤ K :=
    (PParabolic.Analysis.Internal.norm_finiteRangeProjection_apply_le J ξ m (f j t)).trans (hbound j t)
  let u := fun j => (PParabolic.FunctionSpaces.Evolution.memLp_time_of_bound (hm j) (hbound j) p.q).toLp (f j)
  let v := fun m j => (PParabolic.FunctionSpaces.Evolution.memLp_time_of_bound (hpm m j) (hpb m j) p.q).toLp
    (fun t => P m (f j t))
  apply Wiener.Evolution.totallyBounded_range_of_uniform_approximation u v
  · intro m
    exact PParabolic.FunctionSpaces.Internal.Evolution.totallyBounded_range_projected_timeLp (PParabolic.Analysis.finiteRangeSpan J ξ m) p hbt f hm hbound htrans
  · intro ε hε
    obtain ⟨_, _, herr⟩ := hfamily b T z hz A hA
    obtain ⟨m, hmerr⟩ := (herr (ε ^ p.val) (Real.rpow_pos_of_pos hε _)).exists
    refine ⟨m, fun j => ?_⟩
    have hd : dist (u j) (v m j) ^ p.val < ε ^ p.val := by
      rw [Wiener.Evolution.lp_distance_rpow_eq_integral p]
      calc
        (∫ t, ‖f j t - P m (f j t)‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
            ∫ t, ‖J (z j t) - P m (J (z j t))‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
          apply integral_congr_ae
          filter_upwards [hJ j] with t ht
          rw [show J (z j t) = f j t from ht]
        _ < _ := hmerr j
    exact (Real.rpow_lt_rpow_iff (dist_nonneg) hε.le p.pos).mp hd

/-- Completeness of the original H-valued Lp space turns the criterion into
an actual strong limit along a strictly increasing subsequence. -/
private theorem exists_strictMono_tendsto_timeLp
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    (z : ℕ → PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hz : ∀ j, MemLp (z j) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (A : ℝ) (hA : ∀ j, (∫ t, ‖z j t‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ A)
    (f : ℕ → PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.ValueLp D) {K : ℝ}
    (hm : ∀ j, AEStronglyMeasurable (f j) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hbound : ∀ j t, ‖f j t‖ ≤ K)
    (hJ : ∀ j, (fun t => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap hp (z j t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T] f j)
    (htrans : ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ ρ : ℝ, ∀ hρ : 0 < ρ, ρ < min δ (T - b) → ∀ j,
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time b (T - ρ), ‖f j (PParabolic.FunctionSpaces.Evolution.timeShift hρ.le t) - f j (PParabolic.FunctionSpaces.Evolution.timeRestrict hρ.le t)‖
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T - ρ)) ≤ η) :
    ∃ u : Lp (PParabolic.FunctionSpaces.ValueLp D) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T), ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Tendsto
        (fun j => (PParabolic.FunctionSpaces.Evolution.memLp_time_of_bound (hm (φ j)) (hbound (φ j)) p.q).toLp (f (φ j)))
        atTop (𝓝 u) := by
  have ht := PParabolic.FunctionSpaces.DirichletSpace.totallyBounded_range_timeLp hp hbt z hz A hA f hm hbound hJ htrans
  obtain ⟨u, _, φ, hφ, hlim⟩ :=
    (ht.closure.isCompact_of_isClosed isClosed_closure).tendsto_subseq
      (fun j => subset_closure (mem_range_self j))
  exact ⟨u, φ, hφ, hlim⟩

end Wiener.DirichletSpace
end
