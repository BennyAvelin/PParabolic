/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.API.ExponentGuards

public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletHigher
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletZeroExtension
public import PParabolic.Analysis.L1LqCompactness
import Mathlib.Topology.Sequences
namespace Wiener
end Wiener
namespace Wiener.DirichletSpace
end Wiener.DirichletSpace


/-! Ambient L¹ total boundedness, together with a uniform source gradient bound,
implies subsequence convergence in the source H space. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology

namespace Wiener.DirichletSpace

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D}

/-- The literal ambient zero extension has the produced higher integrability. -/
private theorem toZeroExtensionL1_memLp_higher
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    MemLp (v.toZeroExtensionL1 : PParabolic.Space n → ℝ)
      (ENNReal.ofReal (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.higherExponent hn p hp)) volume := by
  exact ((memLp_indicator_iff_restrict ho.measurableSet.nullMeasurableSet).2
    (PParabolic.FunctionSpaces.DirichletSpace.scalarLp_memLp_higher hp v)).ae_eq v.toZeroExtensionL1_ae.symm

/-- Indicator restriction preserves exactly the higher seminorm of the scalar class. -/
private theorem eLpNorm_toZeroExtensionL1_higher
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    eLpNorm (v.toZeroExtensionL1 : PParabolic.Space n → ℝ)
        (ENNReal.ofReal (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.higherExponent hn p hp)) volume =
      eLpNorm (v.scalarLp : PParabolic.Space n → ℝ)
        (ENNReal.ofReal (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.higherExponent hn p hp)) (PParabolic.FunctionSpaces.spatialMeasure D) := by
  rw [eLpNorm_congr_ae v.toZeroExtensionL1_ae,
    eLpNorm_indicator_eq_eLpNorm_restrict ho.measurableSet.nullMeasurableSet]

/-- The original H class and ambient zero extension agree on the domain. -/
private theorem toValueLp_ae_toZeroExtensionL1
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (v.toZeroExtensionL1 : PParabolic.Space n → ℝ) := by
  have hz := ae_restrict_of_ae (s := D) v.toZeroExtensionL1_ae
  filter_upwards [v.toValueLp_ae hp, hz, ae_restrict_mem ho.measurableSet]
    with x hv hx hxD
  rw [hv, hx, Set.indicator_of_mem hxD]

/-- A uniform bound in the original Euclidean gradient norm produces a finite
ambient higher bound. Neither a value cap nor positivity of R is required. -/
private theorem exists_uniform_zeroExtensionL1_higher_bound
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (v : ℕ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (R : ℝ) (hR : ∀ j, ‖v j‖ ≤ R) :
    ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ j,
      eLpNorm ((v j).toZeroExtensionL1 : PParabolic.Space n → ℝ)
        (ENNReal.ofReal (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.higherExponent hn p hp)) volume ≤ M := by
  obtain ⟨C, hC, hbound⟩ := PParabolic.FunctionSpaces.DirichletSpace.exists_higher_bound (hn := hn) (ho := ho) (hb := hb) hp
  refine ⟨ENNReal.ofReal (C * R), ENNReal.ofReal_ne_top, fun j => ?_⟩
  rw [eLpNorm_toZeroExtensionL1_higher hp]
  exact (ENNReal.toReal_le_toReal (PParabolic.FunctionSpaces.DirichletSpace.scalarLp_memLp_higher hp (v j)).eLpNorm_ne_top
    ENNReal.ofReal_ne_top).mp (by
      rw [ENNReal.toReal_ofReal (mul_nonneg hC ((norm_nonneg (v 0)).trans (hR 0))) ]
      exact (hbound (v j)).trans (mul_le_mul_of_nonneg_left (hR j) hC))

/-- Assuming ambient L¹ total boundedness (`hcompact`) and a uniform source
gradient bound (`hR`), the source H values converge strongly along a strictly
increasing subsequence. -/
theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.exists_toValueLp_subseq_tendsto_of_totallyBounded_zeroExtension
    (hp : PParabolic.IsEnergyExponent n p)
    (v : ℕ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (R : ℝ) (hR : ∀ j, ‖v j‖ ≤ R)
    (hcompact : TotallyBounded (Set.range (fun j => (v j).toZeroExtensionL1))) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ q : PParabolic.FunctionSpaces.ValueLp D,
      Tendsto (fun j => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v (σ j))) hp)) atTop (𝓝 q) := by
  obtain ⟨M, hM, hbound⟩ := Wiener.DirichletSpace.exists_uniform_zeroExtensionL1_higher_bound hp v R hR
  obtain ⟨a, _, σ, hσ, ha⟩ :=
    hcompact.closure.isCompact_of_isClosed isClosed_closure |>.tendsto_subseq
      (fun j => subset_closure (Set.mem_range_self j))
  have h1 : CauchySeq (fun j =>
      (Lp.memLp (v (σ j)).toZeroExtensionL1).toLp
        ((v (σ j)).toZeroExtensionL1 : PParabolic.Space n → ℝ)) := by
    simpa only [Lp.toLp_coeFn, Function.comp_def] using ha.cauchySeq
  obtain ⟨u, hu⟩ := PParabolic.Analysis.Internal.exists_Lp_two_limit_of_one_cauchy_of_bounded
    (PParabolic.FunctionSpaces.DirichletSpace.higherExponent_gt_two (hn := hn) hp)
    (fun j => Lp.memLp (v (σ j)).toZeroExtensionL1) hM
    (fun j => hbound (σ j)) h1
  let q : PParabolic.FunctionSpaces.ValueLp D := ((Lp.memLp u).restrict D).toLp (u : PParabolic.Space n → ℝ)
  refine ⟨σ, hσ, q, (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ q).mpr ?_⟩
  have hq : (q : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (u : PParabolic.Space n → ℝ) :=
    ((Lp.memLp u).restrict D).coeFn_toLp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => bot_le)
  exact Eventually.of_forall fun j =>
    (eLpNorm_congr_ae ((Wiener.DirichletSpace.toValueLp_ae_toZeroExtensionL1 hp (v (σ j))).sub hq)).trans_le
      (eLpNorm_mono_measure _ Measure.restrict_le_self)

end Wiener.DirichletSpace
end
