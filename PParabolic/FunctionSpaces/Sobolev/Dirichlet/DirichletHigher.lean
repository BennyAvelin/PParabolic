/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletBanach
public import PParabolic.FunctionSpaces.Sobolev.SobolevHigher
import Mathlib.Analysis.Normed.Operator.Banach
namespace Wiener
end Wiener
namespace Wiener.DirichletSpace
end Wiener.DirichletSpace


/-! Higher integrability for the actual Dirichlet space with its Euclidean
weak-gradient norm. This prepares the uncapped compact embedding; no compactness
or higher-integrability assumption is used. -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

noncomputable section

namespace Wiener.DirichletSpace

/-- The literal higher Sobolev exponent, depending only on dimension and p. -/
def _root_.PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.higherExponent {n : ℕ} (_hn : 2 ≤ n) (p : PParabolic.Exponent)
    (_hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) : ℝ :=
  PParabolic.FunctionSpaces.Internal.higherSobolevExponent n p

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D}

theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.higherExponent_gt_two (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) :
    2 < PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.higherExponent hn p hp :=
  (PParabolic.FunctionSpaces.Internal.higher_sobolev_exponents_valid hn p hp).2.2.2.1

instance _root_.PParabolic.FunctionSpaces.DirichletSpace.higherExponent_fact_one_le (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) :
    Fact (1 ≤ ENNReal.ofReal (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.higherExponent hn p hp)) :=
  ⟨by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal
      (le_of_lt (lt_trans (by norm_num : (1 : ℝ) < 2) (PParabolic.FunctionSpaces.DirichletSpace.higherExponent_gt_two hp)))⟩

/-- Every actual scalar AE class has the produced higher integrability. -/
theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.scalarLp_memLp_higher (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (u : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    MemLp (u.scalarLp : PParabolic.Space n → ℝ) (ENNReal.ofReal (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.higherExponent hn p hp))
      (PParabolic.FunctionSpaces.spatialMeasure D) := by
  obtain ⟨w, hv, _⟩ := u.toClass.property
  exact ((PParabolic.FunctionSpaces.W10pFunction.Internal.memLp_higher (u := w) hn p hp hb)).ae_eq hv.symm

/-- The higher Lq value retains exactly the source scalar AE class. -/
def _root_.PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toHigherLp (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (u : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    Lp ℝ (ENNReal.ofReal (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.higherExponent hn p hp)) (PParabolic.FunctionSpaces.spatialMeasure D) :=
  (PParabolic.FunctionSpaces.DirichletSpace.scalarLp_memLp_higher hp u).toLp u.scalarLp

private theorem toHigherLp_ae (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (u : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toHigherLp (u := u) hp) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (u.scalarLp : PParabolic.Space n → ℝ) :=
  (PParabolic.FunctionSpaces.DirichletSpace.scalarLp_memLp_higher hp u).coeFn_toLp

@[simp] theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.toHigherLp_add (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (u v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toHigherLp (u := (u + v)) hp) = (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toHigherLp (u := u) hp) + (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toHigherLp (u := v) hp) := by
  apply Lp.ext
  filter_upwards [Wiener.DirichletSpace.toHigherLp_ae hp (u + v), Wiener.DirichletSpace.toHigherLp_ae hp u, Wiener.DirichletSpace.toHigherLp_ae hp v,
    Lp.coeFn_add ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toHigherLp (u := u) hp)) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toHigherLp (u := v) hp)), Lp.coeFn_add u.scalarLp v.scalarLp]
    with x huv hu hv hsum hscalar
  simp only [Pi.add_apply] at hsum hscalar
  rw [huv, hsum, hu, hv, PParabolic.FunctionSpaces.DirichletSpace.scalarLp_add]
  exact hscalar

@[simp] theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.toHigherLp_smul (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (c : ℝ) (u : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toHigherLp (u := (c • u)) hp) = c • (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toHigherLp (u := u) hp) := by
  apply Lp.ext
  filter_upwards [Wiener.DirichletSpace.toHigherLp_ae hp (c • u), Wiener.DirichletSpace.toHigherLp_ae hp u,
    Lp.coeFn_smul c ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toHigherLp (u := u) hp)), Lp.coeFn_smul c u.scalarLp]
    with x hcu hu hsmul hscalar
  rw [hcu, hsmul, Pi.smul_apply, hu, PParabolic.FunctionSpaces.DirichletSpace.scalarLp_smul]
  exact hscalar

/-- The produced higher-integrability value map is real linear. -/
def _root_.PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toHigherLinear (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) :
    PParabolic.FunctionSpaces.DirichletSpace hn p ho hb →ₗ[ℝ]
      Lp ℝ (ENNReal.ofReal (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.higherExponent hn p hp)) (PParabolic.FunctionSpaces.spatialMeasure D) where
  toFun := PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toHigherLp hp
  map_add' := PParabolic.FunctionSpaces.DirichletSpace.toHigherLp_add hp
  map_smul' := PParabolic.FunctionSpaces.DirichletSpace.toHigherLp_smul hp

/-- Closedness follows from uniqueness of limits in measure of the same scalar class. -/
theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.continuous_toHigherLinear (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) :
    Continuous (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toHigherLinear (hn := hn) (ho := ho) (hb := hb) hp) := by
  apply LinearMap.continuous_of_seq_closed_graph
  intro us u v hu hv
  have hs := tendstoInMeasure_of_tendsto_Lp
    ((PParabolic.FunctionSpaces.DirichletSpace.continuous_scalarLp.tendsto u).comp hu)
  have ht := tendstoInMeasure_of_tendsto_Lp hv
  apply Lp.ext
  exact ((Wiener.DirichletSpace.toHigherLp_ae hp u).trans
    (tendstoInMeasure_ae_unique hs
      (TendstoInMeasure.congr_left (fun k => Wiener.DirichletSpace.toHigherLp_ae hp (us k)) ht))).symm

/-- The actual higher Lq inclusion, bounded for the source Euclidean gradient norm. -/
def _root_.PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toHigherContinuousLinearMap (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) :
    PParabolic.FunctionSpaces.DirichletSpace hn p ho hb →L[ℝ]
      Lp ℝ (ENNReal.ofReal (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.higherExponent hn p hp)) (PParabolic.FunctionSpaces.spatialMeasure D) :=
  ⟨PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toHigherLinear hp, PParabolic.FunctionSpaces.DirichletSpace.continuous_toHigherLinear hp⟩

@[simp] theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.toHigherContinuousLinearMap_apply
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (u : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toHigherContinuousLinearMap hp u = (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toHigherLp (u := u) hp) := rfl

/-- The constant is the operator norm and is fixed before every source vector. -/
theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.exists_higher_bound (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      (eLpNorm (u.scalarLp : PParabolic.Space n → ℝ)
        (ENNReal.ofReal (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.higherExponent hn p hp)) (PParabolic.FunctionSpaces.spatialMeasure D)).toReal ≤ C * ‖u‖ := by
  let T := PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toHigherContinuousLinearMap (hn := hn) (ho := ho) (hb := hb) hp
  refine ⟨‖T‖, norm_nonneg _, fun u => ?_⟩
  have hnorm : ‖T u‖ = (eLpNorm (u.scalarLp : PParabolic.Space n → ℝ)
      (ENNReal.ofReal (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.higherExponent hn p hp)) (PParabolic.FunctionSpaces.spatialMeasure D)).toReal :=
    Lp.norm_toLp _ (PParabolic.FunctionSpaces.DirichletSpace.scalarLp_memLp_higher hp u)
  rw [← hnorm]
  exact T.le_opNorm u

/-- Source-faithful higher integrability, with both witnesses before the function.
All membership and continuity premises are proved inside this theorem's dependencies. -/
private theorem exists_higher_integrability (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) :
    ∃ q : ℝ, 2 < q ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ u : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      MemLp (u.scalarLp : PParabolic.Space n → ℝ) (ENNReal.ofReal q) (PParabolic.FunctionSpaces.spatialMeasure D) ∧
      (eLpNorm (u.scalarLp : PParabolic.Space n → ℝ) (ENNReal.ofReal q)
        (PParabolic.FunctionSpaces.spatialMeasure D)).toReal ≤ C * ‖u‖ := by
  obtain ⟨C, hC, hbound⟩ := PParabolic.FunctionSpaces.DirichletSpace.exists_higher_bound (hn := hn) (ho := ho) (hb := hb) hp
  exact ⟨PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.higherExponent hn p hp, PParabolic.FunctionSpaces.DirichletSpace.higherExponent_gt_two hp, C, hC,
    fun u => ⟨PParabolic.FunctionSpaces.DirichletSpace.scalarLp_memLp_higher hp u, hbound u⟩⟩

/-- Dimension and p choose q before the domain; the domain then chooses one bound
for every source vector. This records the precise constant dependence. -/
private theorem exists_uniform_higher_integrability {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) :
    ∃ q : ℝ, 2 < q ∧ ∀ (D : Set (PParabolic.Space n)) (ho : IsOpen D)
      (hb : Bornology.IsBounded D), ∃ C : ℝ, 0 ≤ C ∧
      ∀ u : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
        MemLp (u.scalarLp : PParabolic.Space n → ℝ) (ENNReal.ofReal q) (PParabolic.FunctionSpaces.spatialMeasure D) ∧
        (eLpNorm (u.scalarLp : PParabolic.Space n → ℝ) (ENNReal.ofReal q)
          (PParabolic.FunctionSpaces.spatialMeasure D)).toReal ≤ C * ‖u‖ := by
  refine ⟨PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.higherExponent hn p hp, PParabolic.FunctionSpaces.DirichletSpace.higherExponent_gt_two hp, fun D ho hb => ?_⟩
  obtain ⟨C, hC, hbound⟩ := PParabolic.FunctionSpaces.DirichletSpace.exists_higher_bound (hn := hn) (ho := ho) (hb := hb) hp
  exact ⟨C, hC, fun u => ⟨PParabolic.FunctionSpaces.DirichletSpace.scalarLp_memLp_higher hp u, hbound u⟩⟩

/-- The original H representative has the same produced higher integrability. -/
private theorem toValueLp_memLp_higher (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (u : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    MemLp ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := u) hp) : PParabolic.Space n → ℝ) (ENNReal.ofReal (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.higherExponent hn p hp))
      (PParabolic.FunctionSpaces.spatialMeasure D) :=
  (PParabolic.FunctionSpaces.DirichletSpace.scalarLp_memLp_higher hp u).ae_eq (PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hp u).symm

/-- The actual H value also satisfies a uniform higher Lq bound in the gradient norm. -/
private theorem exists_toValueLp_higher_bound (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      (eLpNorm ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := u) hp) : PParabolic.Space n → ℝ)
        (ENNReal.ofReal (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.higherExponent hn p hp)) (PParabolic.FunctionSpaces.spatialMeasure D)).toReal ≤ C * ‖u‖ := by
  obtain ⟨C, hC, hbound⟩ := PParabolic.FunctionSpaces.DirichletSpace.exists_higher_bound (hn := hn) (ho := ho) (hb := hb) hp
  refine ⟨C, hC, fun u => ?_⟩
  rw [eLpNorm_congr_ae (PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hp u)]
  exact hbound u

end Wiener.DirichletSpace
end
