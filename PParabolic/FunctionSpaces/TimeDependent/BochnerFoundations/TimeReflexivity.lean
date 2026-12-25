/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.ProductAndPairing
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletReflexivity
public import PParabolic.Analysis.Exponent
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Analysis.Normed.Module.DoubleDual

import PParabolic.Analysis.BochnerFoundations.WeakCompactness
import PParabolic.Analysis.LpDuality.Representation
import PParabolic.Analysis.BidualTransfer
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.Sequences
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.LinearAlgebra.Countable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! Reflexivity and duality for Bochner spaces over finite time intervals. -/

public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
namespace Wiener.BochnerFoundations

private theorem separableSpace_strongDual {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [SeparableSpace X]
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)) :
    SeparableSpace (StrongDual ℝ X) := by
  classical
  let K : Set (WeakDual ℝ X) := WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1
  have hK : IsCompact K := WeakDual.isCompact_closedBall 0 1
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : MetrizableSpace K := WeakDual.metrizable_of_isCompact ℝ X K hK
  let : SeparableSpace K := inferInstance
  obtain ⟨D, hDcount, hDdense⟩ := exists_countable_dense K
  let A : Set (StrongDual ℝ X) :=
    (fun z : K => WeakDual.toStrongDual z.val) '' D
  have hAcount : A.Countable := hDcount.image _
  let S := (Submodule.span ℝ A).topologicalClosure
  have hSclosed : IsClosed (S : Set (StrongDual ℝ X)) :=
    Submodule.isClosed_topologicalClosure _
  have hSsep : IsSeparable (S : Set (StrongDual ℝ X)) :=
    (hAcount.isSeparable.span (R := ℝ)).closure
  have hStop : S = ⊤ := by
    apply top_unique
    intro f _
    by_contra hf
    obtain ⟨F, c, hbelow, habove⟩ :=
      geometric_hahn_banach_closed_point S.convex hSclosed hf
    have hvanish (a : StrongDual ℝ X) (ha : a ∈ S) : F a = 0 := by
      by_contra hFa
      let r : ℝ := (c + 1) / F a
      have hrmem : r • a ∈ S := S.smul_mem r ha
      have hr := hbelow (r • a) hrmem
      have hreq : F (r • a) = c + 1 := by
        rw [map_smul]
        dsimp [r]
        field_simp [hFa]
      linarith only [hr, hreq]
    obtain ⟨x, hx⟩ := hX F
    have hEval (a : StrongDual ℝ X) : a x = F a :=
      congrArg (fun G : StrongDual ℝ (StrongDual ℝ X) => G a) hx
    have hzeroD : EqOn (fun z : K => z.val x) (fun _ => (0 : ℝ)) D := by
      intro z hz
      exact (hEval _).trans (hvanish _
        ((Submodule.span ℝ A).le_topologicalClosure
          (Submodule.subset_span ⟨z, hz, rfl⟩)))
    have hcont : Continuous (fun z : K => z.val x) :=
      (WeakDual.eval_continuous x).comp continuous_subtype_val
    have hzeroK : ∀ z : K, z.val x = 0 :=
      fun z => congrFun (hcont.ext_on hDdense continuous_const hzeroD) z
    obtain ⟨a, ha, hax⟩ := exists_dual_vector'' ℝ x
    have haK : StrongDual.toWeakDual a ∈ K := by
      change dist a 0 ≤ 1
      simpa only [dist_zero_right] using ha
    have hxzero : x = 0 := by
      apply norm_eq_zero.mp
      have haxreal : a x = ‖x‖ := by simpa using hax
      rw [← haxreal]
      exact hzeroK ⟨StrongDual.toWeakDual a, haK⟩
    have hFf : F f = 0 := by
      rw [← hEval, hxzero, map_zero]
    have hcpos : 0 < c := by simpa only [map_zero] using hbelow 0 S.zero_mem
    linarith only [hFf, hcpos, habove]
  apply isSeparable_univ_iff.mp
  simpa [hStop] using hSsep



namespace DominatedVectorRN
/-- Scalar signed RN densities with the actual pointwise operator bound. -/
private theorem scalar_densities {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure α) [IsFiniteMeasure μ]
    (ν : VectorMeasure α E) (g : α → ℝ) (hg : Integrable g μ)
    (hν : ∀ s, MeasurableSet s → ‖ν s‖ ≤ ∫ t in s, g t ∂μ) :
    ∃ ρ : StrongDual ℝ E → α → ℝ,
      (∀ L, Integrable (ρ L) μ) ∧
      (∀ L s, MeasurableSet s → L (ν s) = ∫ t in s, ρ L t ∂μ) ∧
      (∀ L, ∀ᵐ t ∂μ, ‖ρ L t‖ ≤ ‖L‖ * g t) := by
  let m (L : StrongDual ℝ E) : SignedMeasure α := ν.mapRange L.toAddMonoidHom L.continuous
  have hac (L : StrongDual ℝ E) : m L ≪ᵥ μ.toENNRealVectorMeasure := by
    apply VectorMeasure.AbsolutelyContinuous.mk
    intro s hs hzero
    have hμs : μ s = 0 := by
      simpa only [Measure.toENNRealVectorMeasure_apply_measurable hs] using hzero
    have hz : ν s = 0 := by
      apply norm_eq_zero.mp
      apply le_antisymm _ (norm_nonneg _)
      simpa only [Measure.restrict_eq_zero.mpr hμs, integral_zero_measure] using hν s hs
    change L (ν s) = 0
    rw [hz, map_zero]
  let ρ (L : StrongDual ℝ E) : α → ℝ := (m L).rnDeriv μ
  have hi (L) : Integrable (ρ L) μ := SignedMeasure.integrable_rnDeriv (m L) μ
  have he (L : StrongDual ℝ E) (s) (hs : MeasurableSet s) :
      L (ν s) = ∫ t in s, ρ L t ∂μ := by
    have hRN := SignedMeasure.withDensityᵥ_rnDeriv_eq (m L) μ (hac L)
    have h := congrArg (fun v : SignedMeasure α => v s) hRN
    rw [withDensityᵥ_apply (hi L) hs] at h
    exact h.symm
  refine ⟨ρ, hi, he, fun L => ?_⟩
  have hup : (ρ L) ≤ᵐ[μ] fun t => ‖L‖ * g t := by
    apply ae_le_of_forall_setIntegral_le (hi L) (hg.const_mul ‖L‖)
    intro s hs _
    rw [← he L s hs, integral_const_mul]
    exact (le_abs_self _).trans ((L.le_opNorm (ν s)).trans
      (mul_le_mul_of_nonneg_left (hν s hs) (norm_nonneg L)))
  have hlo : (fun t => -ρ L t) ≤ᵐ[μ] fun t => ‖L‖ * g t := by
    apply ae_le_of_forall_setIntegral_le (hi L).neg (hg.const_mul ‖L‖)
    intro s hs _
    change (∫ t in s, -(ρ L t) ∂μ) ≤ ∫ t in s, ‖L‖ * g t ∂μ
    rw [integral_neg, ← he L s hs, integral_const_mul]
    exact (neg_le_abs _).trans ((L.le_opNorm (ν s)).trans
      (mul_le_mul_of_nonneg_left (hν s hs) (norm_nonneg L)))
  filter_upwards [hup, hlo] with t ht ht'
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨neg_le.mp ht', ht⟩


/-- Extend the bounded rational-linear observations from a dense subspace.
The extension is uniformly continuous; additivity and real linearity follow
by density and continuity. Reflexivity produces the original E-valued vector. -/
private theorem pointwise_reconstruction {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (S : Submodule ℚ (StrongDual ℝ E))
    (hS : DenseRange (fun L : S => (L : StrongDual ℝ E)))
    (r : S → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hadd : ∀ L M, r (L + M) = r L + r M)
    (hsmul : ∀ (q : ℚ) L, r (q • L) = q • r L)
    (hbound : ∀ L, ‖r L‖ ≤ C * ‖(L : StrongDual ℝ E)‖) :
    ∃ x : E, ‖x‖ ≤ C ∧ ∀ L : S, (L : StrongDual ℝ E) x = r L := by
  let A : S →ₗ[ℚ] ℝ := { toFun := r, map_add' := hadd, map_smul' := hsmul }
  let K : ℝ≥0 := NNReal.mk C hC
  have hKC : (K : ℝ) = C := rfl
  have hAlip : LipschitzWith K (fun L : S => A L) := by
    apply LipschitzWith.of_dist_le_mul
    intro L M
    have hd : dist L M = ‖(L : StrongDual ℝ E)-(M : StrongDual ℝ E)‖ :=
      dist_eq_norm (L : StrongDual ℝ E) (M : StrongDual ℝ E)
    have hh := hbound (L-M)
    have heq : r (L-M) = r L-r M := A.map_sub L M
    rw [heq] at hh
    simpa only [hd, dist_eq_norm, hKC, A, LinearMap.coe_mk, AddHom.coe_mk,
      Submodule.coe_sub] using hh
  have hi : IsUniformInducing (fun L : S => (L : StrongDual ℝ E)) :=
    isUniformEmbedding_subtype_val.isUniformInducing
  let hd := hi.isDenseInducing hS
  let Bf : StrongDual ℝ E → ℝ := hd.extend (fun L : S => A L)
  have hcont : Continuous Bf :=
    (uniformContinuous_uniformly_extend hi hS hAlip.uniformContinuous).continuous
  have hBeq (L : S) : Bf (L : StrongDual ℝ E) = r L :=
    uniformly_extend_of_ind hi hS hAlip.uniformContinuous L
  have haddB (L M : StrongDual ℝ E) : Bf (L + M) = Bf L + Bf M := by
    exact hS.induction_on₂
      (isClosed_eq (hcont.comp continuous_add)
        ((hcont.comp continuous_fst).add (hcont.comp continuous_snd)))
      (fun L M => by
        change Bf ((L + M : S) : StrongDual ℝ E) = _
        rw [hBeq, hBeq, hBeq, hadd]) L M
  have hBzero : Bf 0 = 0 := by
    have hz := haddB 0 0
    simp only [zero_add] at hz
    linarith only [hz]
  let Badd : StrongDual ℝ E →+ ℝ :=
    { toFun := Bf, map_zero' := hBzero, map_add' := haddB }
  let B : StrongDual ℝ (StrongDual ℝ E) := Badd.toRealLinearMap hcont
  have hB (L : StrongDual ℝ E) : ‖B L‖ ≤ C * ‖L‖ := by
    exact hS.induction_on L (isClosed_le hcont.norm (by fun_prop))
      (fun L => by change ‖Bf (L : StrongDual ℝ E)‖ ≤ _; rw [hBeq]; exact hbound L)
  obtain ⟨x, hx⟩ := hE B
  have he (L : StrongDual ℝ E) : L x = B L := by
    exact congrArg (fun Z : StrongDual ℝ (StrongDual ℝ E) => Z L) hx
  refine ⟨x, NormedSpace.norm_le_dual_bound ℝ x hC (fun L => by rw [he]; exact hB L), ?_⟩
  intro L
  rw [he]
  exact hBeq L

private theorem norm_le_of_dense_dual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Submodule ℚ (StrongDual ℝ E))
    (hS : DenseRange (fun L : S => (L : StrongDual ℝ E)))
    (x : E) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ L : S, ‖(L : StrongDual ℝ E) x‖ ≤ C * ‖(L : StrongDual ℝ E)‖) : ‖x‖ ≤ C := by
  apply NormedSpace.norm_le_dual_bound ℝ x hC
  intro L
  exact hS.induction_on L (isClosed_le (by fun_prop) (by fun_prop)) h

private theorem norm_eq_iSup_dense_dual {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Submodule ℚ (StrongDual ℝ E))
    (hS : DenseRange (fun L : S => (L : StrongDual ℝ E))) (x : E) :
    ‖x‖ = ⨆ L : S, ‖(L : StrongDual ℝ E) x‖ / ‖(L : StrongDual ℝ E)‖ := by
  have hle (L : S) : ‖(L : StrongDual ℝ E) x‖ / ‖(L : StrongDual ℝ E)‖ ≤ ‖x‖ := by
    by_cases hL : (L : StrongDual ℝ E) = 0
    · simp only [hL, zero_apply, norm_zero, zero_div, norm_nonneg]
    · apply (div_le_iff₀ (norm_pos_iff.mpr hL)).2
      simpa only [mul_comm] using (L : StrongDual ℝ E).le_opNorm x
  have hb : BddAbove (range fun L : S => ‖(L : StrongDual ℝ E) x‖ / ‖(L : StrongDual ℝ E)‖) :=
    ⟨‖x‖, by rintro y ⟨L, rfl⟩; exact hle L⟩
  apply le_antisymm
  · apply norm_le_of_dense_dual S hS x _
    · have h0 := le_ciSup hb (0 : S)
      simpa only [Submodule.coe_zero, zero_apply, norm_zero, zero_div] using h0
    · intro L
      by_cases hL : (L : StrongDual ℝ E) = 0
      · simp only [hL, zero_apply, norm_zero, mul_zero, le_refl]
      · exact (div_le_iff₀ (norm_pos_iff.mpr hL)).mp (le_ciSup hb L)
  · exact ciSup_le hle

private theorem aestronglyMeasurable_of_dense_dual
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SeparableSpace E] (μ : Measure α) (S : Submodule ℚ (StrongDual ℝ E)) [Countable S]
    (hS : DenseRange (fun L : S => (L : StrongDual ℝ E)))
    (f : α → E) (hf : ∀ L : S, AEMeasurable (fun t => (L : StrongDual ℝ E) (f t)) μ) :
    AEStronglyMeasurable f μ := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  have hdist (v : E) : AEMeasurable (fun t => dist (f t) v) μ := by
    have hi : AEMeasurable
        (fun t => ⨆ L : S, ‖(L : StrongDual ℝ E) (f t) - (L : StrongDual ℝ E) v‖ /
          ‖(L : StrongDual ℝ E)‖) μ :=
      AEMeasurable.iSup (fun L => ((hf L).sub_const _).norm.div_const _)
    convert hi using 1
    funext t
    rw [dist_eq_norm, norm_eq_iSup_dense_dual S hS]
    congr 1
    funext L
    rw [map_sub]
  let balls : Set (Set E) := {s | ∃ x r, s = Metric.ball x r}
  have hballs : TopologicalSpace.IsTopologicalBasis balls := by
    apply TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
    · rintro s ⟨x,r,rfl⟩
      exact Metric.isOpen_ball
    · intro x s hx hs
      obtain ⟨r,hr,hball⟩ := Metric.nhds_basis_ball.mem_iff.mp (hs.mem_nhds hx)
      exact ⟨Metric.ball x r, ⟨x,r,rfl⟩, Metric.mem_ball_self hr, hball⟩
  obtain ⟨basis,hbasisSub,hbasisCountable,hbasis⟩ := hballs.exists_countable
  have hball : ∀ B ∈ basis, NullMeasurableSet (f ⁻¹' B) μ := by
    rintro B hB
    obtain ⟨v,r,rfl⟩ := hbasisSub hB
    exact (hdist v).nullMeasurable measurableSet_Iio
  let m0 : MeasurableSpace α := inferInstance
  have hm : @Measurable (NullMeasurableSpace α μ) E _ _ f := by
    apply measurable_of_isOpen
    intro s hs
    obtain ⟨bs,hbsSub,hbsCountable,hseq⟩ := hbasis.exists_countable_biUnion_of_isOpen hs
    have : Countable bs := hbsCountable.to_subtype
    have hp : (fun t : NullMeasurableSpace α μ => f t) ⁻¹' s =
        ⋃ z : bs, (fun t : NullMeasurableSpace α μ => f t) ⁻¹' (z : Set E) := by
      rw [hseq]
      ext t
      simp only [mem_preimage, mem_iUnion, Subtype.exists, exists_prop]
    rw [hp]
    exact NullMeasurableSet.iUnion (fun z => hball z.1 (hbsSub z.2))
  have hn : @NullMeasurable α E m0 (borel E) f μ := fun s hs => hm hs
  exact aestronglyMeasurable_iff_nullMeasurable_separable.mpr
    ⟨hn, ⟨univ, isSeparable_univ_iff.mpr inferInstance, Eventually.of_forall (fun _ => mem_univ _)⟩⟩


/-- Countably many scalar identities are made simultaneous before the vector
is reconstructed. No uncountable intersection of full-measure sets is used. -/
private theorem exists_density_of_dual_separable {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SeparableSpace E]
    [SeparableSpace (StrongDual ℝ E)]
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (μ : Measure α) [IsFiniteMeasure μ] (ν : VectorMeasure α E)
    (g : α → ℝ) (hg : Integrable g μ) (hg_nonneg : ∀ᵐ t ∂μ, 0 ≤ g t)
    (hν : ∀ s, MeasurableSet s → ‖ν s‖ ≤ ∫ t in s, g t ∂μ) :
    ∃ f : α → E, Integrable f μ ∧
      (∀ s, MeasurableSet s → ν s = ∫ t in s, f t ∂μ) ∧
      (∀ᵐ t ∂μ, ‖f t‖ ≤ g t) := by
  classical
  obtain ⟨ρ, hi, he, hb⟩ := scalar_densities μ ν g hg hν
  let S : Submodule ℚ (StrongDual ℝ E) := Submodule.span ℚ (range (denseSeq (StrongDual ℝ E)))
  have hS : DenseRange (fun L : S => (L : StrongDual ℝ E)) := by
    have hr : range (denseSeq (StrongDual ℝ E)) ⊆ range (fun L : S => (L : StrongDual ℝ E)) := by
      rintro L ⟨n,rfl⟩
      exact ⟨⟨denseSeq (StrongDual ℝ E) n, Submodule.subset_span (mem_range_self n)⟩,rfl⟩
    exact fun L => closure_mono hr (denseRange_denseSeq (StrongDual ℝ E) L)
  have hadd (L M : S) : ρ ((L+M : S) : StrongDual ℝ E) =ᵐ[μ]
      fun t => ρ (L : StrongDual ℝ E) t + ρ (M : StrongDual ℝ E) t := by
    apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ (hi _) ((hi _).add (hi _))
    intro s hs _
    simp only [Pi.add_apply]
    rw [integral_add (hi _).integrableOn (hi _).integrableOn,
      ← he _ s hs, ← he _ s hs, ← he _ s hs]
    rfl
  have hsmul (q : ℚ) (L : S) : ρ ((q • L : S) : StrongDual ℝ E) =ᵐ[μ]
      fun t => q • ρ (L : StrongDual ℝ E) t := by
    have hh : ρ ((q : ℝ) • (L : StrongDual ℝ E)) =ᵐ[μ]
        fun t => (q : ℝ) * ρ (L : StrongDual ℝ E) t := by
      apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ (hi _) ((hi _).const_mul (q : ℝ))
      intro s hs _
      rw [integral_const_mul, ← he _ s hs, ← he _ s hs]
      rfl
    simpa only [Submodule.coe_smul, ← Rat.cast_smul_eq_qsmul ℝ q, smul_eq_mul] using hh
  have ha : ∀ᵐ t ∂μ, ∀ L M : S,
      ρ ((L+M : S) : StrongDual ℝ E) t =
        ρ (L : StrongDual ℝ E) t + ρ (M : StrongDual ℝ E) t :=
    ae_all_iff.mpr (fun L => ae_all_iff.mpr (fun M => hadd L M))
  have hs : ∀ᵐ t ∂μ, ∀ (q : ℚ) (L : S),
      ρ ((q • L : S) : StrongDual ℝ E) t = q • ρ (L : StrongDual ℝ E) t :=
    ae_all_iff.mpr (fun q => ae_all_iff.mpr (fun L => hsmul q L))
  have hbound : ∀ᵐ t ∂μ, ∀ L : S, ‖ρ (L : StrongDual ℝ E) t‖ ≤ ‖(L : StrongDual ℝ E)‖ * g t :=
    ae_all_iff.mpr (fun L => hb (L : StrongDual ℝ E))
  have hex : ∀ᵐ t ∂μ, ∃! x : E,
      ‖x‖ ≤ g t ∧ ∀ L : S, (L : StrongDual ℝ E) x = ρ (L : StrongDual ℝ E) t := by
    filter_upwards [hg_nonneg,ha,hs,hbound] with t hgt hat hst hbt
    obtain ⟨x,hx,hxr⟩ := pointwise_reconstruction hE S hS
      (fun L => ρ (L : StrongDual ℝ E) t) (g t) hgt hat hst
      (fun L => by simpa only [mul_comm] using hbt L)
    refine ⟨x, ⟨hx,hxr⟩, fun y hy => ?_⟩
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr
    intro L
    exact hS.induction_on L (isClosed_eq (by fun_prop) (by fun_prop))
      (fun L => (hy.2 L).trans (hxr L).symm)
  obtain ⟨f,hf⟩ := Filter.skolem.mp hex
  have hfnorm : ∀ᵐ t ∂μ, ‖f t‖ ≤ g t := hf.mono (fun _ ht => ht.1.1)
  have hfL (L : S) : (fun t => (L : StrongDual ℝ E) (f t)) =ᵐ[μ] ρ (L : StrongDual ℝ E) :=
    hf.mono (fun _ ht => ht.1.2 L)
  have hfm : AEStronglyMeasurable f μ :=
    aestronglyMeasurable_of_dense_dual μ S hS f (fun L =>
      ((hi (L : StrongDual ℝ E)).aestronglyMeasurable.aemeasurable).congr (hfL L).symm)
  have hfi : Integrable f μ := hg.mono' hfm hfnorm
  refine ⟨f,hfi,fun s hs => ?_,hfnorm⟩
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr
  intro L
  refine hS.induction_on L (isClosed_eq (by fun_prop) (by fun_prop)) (fun L => ?_)
  calc
    (L : StrongDual ℝ E) (ν s) = ∫ t in s, ρ (L : StrongDual ℝ E) t ∂μ := he _ s hs
    _ = ∫ t in s, (L : StrongDual ℝ E) (f t) ∂μ :=
      integral_congr_ae (ae_restrict_of_ae (hfL L).symm)
    _ = (L : StrongDual ℝ E) (∫ t in s, f t ∂μ) :=
      (L : StrongDual ℝ E).integral_comp_comm hfi.integrableOn

private theorem exists_dominated_time_vector_density
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [SeparableSpace E]
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (b T : ℝ) (ν : VectorMeasure (PParabolic.FunctionSpaces.Evolution.Time b T) E)
    (g : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (hg : Integrable g (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hg_nonneg : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, 0 ≤ g t)
    (hν : ∀ (s : Set (PParabolic.FunctionSpaces.Evolution.Time b T)), MeasurableSet s →
      ‖ν s‖ ≤ ∫ t in s, g t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :
    ∃ f : PParabolic.FunctionSpaces.Evolution.Time b T → E,
      Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∀ (s : Set (PParabolic.FunctionSpaces.Evolution.Time b T)), MeasurableSet s →
        ν s = ∫ t in s, f t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ‖f t‖ ≤ g t) := by
  let : SeparableSpace (StrongDual ℝ E) :=
    separableSpace_strongDual hE
  exact exists_density_of_dual_separable hE (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ν g hg hg_nonneg hν


end DominatedVectorRN
private instance _root_.Wiener.BochnerFoundations.instHolderConjugateQDual (p : PParabolic.Exponent) : ENNReal.HolderConjugate p.q p.dual.q :=
  p.holder_conjugate
private instance _root_.Wiener.BochnerFoundations.instHolderConjugateQDual_1 (p : PParabolic.Exponent) : ENNReal.HolderConjugate p.dual.q p.q :=
  p.holder_conjugate.symm

private theorem dual_reflexivity {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (StrongDual ℝ X)) := by
  intro B
  refine ⟨B.comp (NormedSpace.inclusionInDoubleDual ℝ X), ?_⟩
  apply ContinuousLinearMap.ext
  intro Z
  obtain ⟨x, rfl⟩ := hX Z
  rfl

-- Algebraic duality reduction. Both pairing-surjectivity premises are
-- constructed below and supplied in the main theorem.
private theorem reflexivity_of_pairing_surjectivity {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {b T : ℝ} (p : PParabolic.Exponent)
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (hpair : Function.Surjective
      ((NormedSpace.inclusionInDoubleDual ℝ X).flip.lpPairing
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) p.dual.q p.q))
    (hpairDual : Function.Surjective
      (ContinuousLinearMap.lpPairing (𝕜 := ℝ)
        (E := StrongDual ℝ (StrongDual ℝ X)) (F := StrongDual ℝ X) (G := ℝ)
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) p.q p.dual.q
        (ContinuousLinearMap.id ℝ (StrongDual ℝ (StrongDual ℝ X))))) :
    Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (Lp X p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))) := by
  let μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b T
  let Q := (NormedSpace.inclusionInDoubleDual ℝ X).flip.lpPairing μ p.dual.q p.q
  let J := LinearIsometryEquiv.ofSurjective
    (NormedSpace.inclusionInDoubleDualLi ℝ (E := X)) hX
  intro B
  obtain ⟨g, hg⟩ := hpairDual (B.comp Q)
  let v : Lp X p.q μ := ContinuousLinearMap.compLp (𝕜 := ℝ) (𝕜' := ℝ)
    (E := StrongDual ℝ (StrongDual ℝ X)) (F := X)
    J.symm.toLinearIsometry.toContinuousLinearMap g
  refine ⟨v, ?_⟩
  apply ContinuousLinearMap.ext
  intro L
  obtain ⟨f, rfl⟩ := hpair L
  have hval := congrArg
    (fun F : StrongDual ℝ (Lp (StrongDual ℝ X) p.dual.q μ) => F f) hg
  change (Q f) v = B (Q f)
  change (Q f) v = (B.comp Q) f
  rw [← hval]
  rw [ContinuousLinearMap.lpPairing_eq_integral,
    ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [ContinuousLinearMap.coeFn_compLp (𝕜 := ℝ) (𝕜' := ℝ)
    (E := StrongDual ℝ (StrongDual ℝ X)) (F := X)
    J.symm.toLinearIsometry.toContinuousLinearMap g] with t ht
  change f t (v t) = g t (f t)
  rw [ht]
  have he := J.apply_symm_apply (g t)
  exact congrArg (fun Z : StrongDual ℝ (StrongDual ℝ X) => Z (f t)) he

-- Actual source-only part of dual representation: every measurable indicator
-- produces a unique element of X*, with the correct small-set power bound.
private theorem exists_indicator_dual_value {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b T : ℝ} (p : PParabolic.Exponent)
    (L : StrongDual ℝ (Lp X p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
    (A : Set (PParabolic.FunctionSpaces.Evolution.Time b T)) (hA : MeasurableSet A) :
    ∃! z : StrongDual ℝ X,
      (∀ x : X, z x = L (indicatorConstLp p.q hA
        (measure_ne_top (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) A) x)) ∧
      ‖z‖ ≤ ‖L‖ * ((PParabolic.FunctionSpaces.Evolution.timeMeasure b T).real A) ^ (1 / p.val) := by
  let μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b T
  let I : X →ₗ[ℝ] Lp X p.q μ := {
    toFun := fun x => indicatorConstLp p.q hA (measure_ne_top μ A) x
    map_add' := fun x y => indicatorConstLp_add.symm
    map_smul' := fun c x => by
      apply Lp.ext
      filter_upwards [indicatorConstLp_coeFn (p := p.q) (hs := hA)
        (hμs := measure_ne_top μ A) (c := c • x),
        Lp.coeFn_smul c (indicatorConstLp p.q hA (measure_ne_top μ A) x),
        indicatorConstLp_coeFn (p := p.q) (hs := hA)
          (hμs := measure_ne_top μ A) (c := x)] with t ht hs hx
      simp only [RingHom.id_apply]
      rw [ht, hs]
      simp only [Pi.smul_apply, hx]
      by_cases htA : t ∈ A
      · rw [Set.indicator_of_mem htA, Set.indicator_of_mem htA]
      · rw [Set.indicator_of_notMem htA, Set.indicator_of_notMem htA, smul_zero] }
  have hI (x : X) : ‖I x‖ ≤ (μ.real A) ^ (1 / p.val) * ‖x‖ := by
    change ‖indicatorConstLp p.q hA (measure_ne_top μ A) x‖ ≤ _
    rw [norm_indicatorConstLp p.q_ne_zero p.q_lt_top.ne, p.q_toReal, mul_comm]
  let IL := I.mkContinuous ((μ.real A) ^ (1 / p.val)) hI
  let z := L.comp IL
  have hz (x : X) : z x = L (indicatorConstLp p.q hA (measure_ne_top μ A) x) := rfl
  refine ⟨z, ⟨hz, ?_⟩, ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound
    · exact mul_nonneg (norm_nonneg L) (Real.rpow_nonneg (ENNReal.toReal_nonneg) _)
    · intro x
      calc
        ‖z x‖ ≤ ‖L‖ * ‖IL x‖ := L.le_opNorm _
        _ ≤ ‖L‖ * ((μ.real A) ^ (1 / p.val) * ‖x‖) :=
          mul_le_mul_of_nonneg_left (hI x) (norm_nonneg L)
        _ = (‖L‖ * (μ.real A) ^ (1 / p.val)) * ‖x‖ := (mul_assoc _ _ _).symm
  · intro w hw
    exact ContinuousLinearMap.ext (fun x => (hw.1 x).trans (hz x).symm)

-- Assemble the actual indicator values into a countably additive X*-valued
-- measure. Countable additivity is in norm, via the shrinking set remainder.
private theorem exists_dual_vector_measure {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b T : ℝ} (p : PParabolic.Exponent)
    (L : StrongDual ℝ (Lp X p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))) :
    ∃ ν : VectorMeasure (PParabolic.FunctionSpaces.Evolution.Time b T) (StrongDual ℝ X),
      (∀ (A : Set (PParabolic.FunctionSpaces.Evolution.Time b T)) (hA : MeasurableSet A) (x : X),
        ν A x = L (indicatorConstLp p.q hA
          (measure_ne_top (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) A) x)) ∧
      ∀ (A : Set (PParabolic.FunctionSpaces.Evolution.Time b T)) (_hA : MeasurableSet A),
        ‖ν A‖ ≤ ‖L‖ * ((PParabolic.FunctionSpaces.Evolution.timeMeasure b T).real A) ^ (1 / p.val) := by
  classical
  let μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b T
  let z (A : Set (PParabolic.FunctionSpaces.Evolution.Time b T)) (hA : MeasurableSet A) : StrongDual ℝ X :=
    (exists_indicator_dual_value p L A hA).choose
  have hz (A) (hA : MeasurableSet A) :=
    (exists_indicator_dual_value p L A hA).choose_spec.1
  let v (A : Set (PParabolic.FunctionSpaces.Evolution.Time b T)) : StrongDual ℝ X :=
    if hA : MeasurableSet A then z A hA else 0
  have hv (A) (hA : MeasurableSet A) : v A = z A hA := dif_pos hA
  have heval (A) (hA : MeasurableSet A) (x : X) :
      v A x = L (indicatorConstLp p.q hA (measure_ne_top μ A) x) := by
    rw [hv A hA]
    exact (hz A hA).1 x
  have hnorm (A) (hA : MeasurableSet A) :
      ‖v A‖ ≤ ‖L‖ * (μ.real A) ^ (1 / p.val) := by
    rw [hv A hA]
    exact (hz A hA).2
  have hempty : v ∅ = 0 := by
    ext x
    rw [heval ∅ MeasurableSet.empty]
    simp only [indicatorConstLp_empty, map_zero, _root_.zero_apply]
  have hadd (A B : Set (PParabolic.FunctionSpaces.Evolution.Time b T)) (hA : MeasurableSet A)
      (hB : MeasurableSet B) (hd : Disjoint A B) : v (A ∪ B) = v A + v B := by
    ext x
    simp only [_root_.add_apply, heval (A ∪ B) (hA.union hB),
      heval A hA, heval B hB]
    rw [indicatorConstLp_disjoint_union hA hB (measure_ne_top μ A) (measure_ne_top μ B) hd, map_add]
  have hcount (f : ℕ → Set (PParabolic.FunctionSpaces.Evolution.Time b T)) (hf : ∀ i, MeasurableSet (f i))
      (hd : Pairwise (Function.onFun Disjoint f)) : HasSum (fun i => v (f i)) (v (⋃ i, f i)) := by
    let P (s : Finset ℕ) := ⋃ i ∈ s, f i
    let U := ⋃ i, f i
    have hPm (s : Finset ℕ) : MeasurableSet (P s) :=
      MeasurableSet.biUnion (s.countable_toSet) (fun i _ => hf i)
    have hUm : MeasurableSet U := MeasurableSet.iUnion hf
    have hPU (s : Finset ℕ) : P s ⊆ U := by
      rintro t ht
      obtain ⟨i, _, hi⟩ := Set.mem_iUnion₂.mp ht
      exact Set.mem_iUnion.mpr ⟨i, hi⟩
    have hPmono : Monotone P := by
      intro s t hst x hx
      obtain ⟨i, hi, hix⟩ := Set.mem_iUnion₂.mp hx
      exact Set.mem_iUnion₂.mpr ⟨i, hst hi, hix⟩
    have hUeq : (⋃ s : Finset ℕ, P s) = U := by
      ext t
      constructor
      · intro ht
        obtain ⟨s, hs⟩ := Set.mem_iUnion.mp ht
        exact hPU s hs
      · intro ht
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ht
        exact Set.mem_iUnion.mpr ⟨{i}, Set.mem_iUnion₂.mpr ⟨i, Finset.mem_singleton_self i, hi⟩⟩
    have hsum (s : Finset ℕ) : v (P s) = ∑ i ∈ s, v (f i) := by
      induction s using Finset.induction_on with
      | empty => simpa only [P, Finset.notMem_empty, Set.iUnion_of_empty,
          Set.iUnion_empty, Finset.sum_empty] using hempty
      | @insert i s hi ih =>
        have hPi : P (insert i s) = f i ∪ P s := by simp only [P, Finset.set_biUnion_insert]
        have hdis : Disjoint (f i) (P s) := by
          apply Set.disjoint_left.mpr
          intro t hti hts
          obtain ⟨j, hj, htj⟩ := Set.mem_iUnion₂.mp hts
          exact Set.disjoint_left.mp (hd (by intro he; exact hi (he ▸ hj))) hti htj
        rw [hPi, hadd (f i) (P s) (hf i) (hPm s) hdis, ih, Finset.sum_insert hi]
    have hmeasure : Tendsto (fun s : Finset ℕ => μ (P s)) atTop (𝓝 (μ U)) := by
      rw [← hUeq]
      exact tendsto_measure_iUnion_atTop hPmono
    have hremain : Tendsto (fun s : Finset ℕ => μ (U \ P s)) atTop (𝓝 0) := by
      have hh := ENNReal.Tendsto.sub (tendsto_const_nhds (x := μ U)) hmeasure
        (Or.inl (measure_ne_top μ U))
      simpa only [tsub_self, ← measure_sdiff (hPU _) (hPm _).nullMeasurableSet
        (measure_ne_top μ _)] using hh
    have hreal : Tendsto (fun s : Finset ℕ => μ.real (U \ P s)) atTop (𝓝 0) := by
      simpa only [measureReal_def, ENNReal.toReal_zero, Function.comp_def] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hremain
    have hpower := hreal.rpow_const_nhds_zero (one_div_pos.mpr p.pos)
    have hbound : Tendsto (fun s : Finset ℕ => ‖L‖ * μ.real (U \ P s) ^ (1 / p.val))
        atTop (𝓝 0) := by simpa only [mul_zero] using hpower.const_mul ‖L‖
    change Tendsto (fun s : Finset ℕ => ∑ i ∈ s, v (f i)) atTop (𝓝 (v U))
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun s => norm_nonneg _) (fun s => ?_) hbound
    have hdis : Disjoint (P s) (U \ P s) := Set.disjoint_sdiff_right
    have hu : P s ∪ (U \ P s) = U := Set.union_sdiff_cancel (hPU s)
    have hvu := hadd (P s) (U \ P s) (hPm s) (hUm.diff (hPm s)) hdis
    rw [hu, hsum s] at hvu
    rw [norm_sub_rev, hvu, add_sub_cancel_left]
    exact hnorm (U \ P s) (hUm.diff (hPm s))
  let ν : VectorMeasure (PParabolic.FunctionSpaces.Evolution.Time b T) (StrongDual ℝ X) := {
    measureOf' := v
    empty' := hempty
    not_measurable' := fun _ hA => dif_neg hA
    m_iUnion' := fun f hf hd => hcount f hf hd }
  exact ⟨ν, heval, hnorm⟩

private theorem exists_half_norm_positive_test {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (z : StrongDual ℝ X) :
    ∃ x : X, ‖x‖ ≤ 1 ∧ ‖z‖ ≤ 2 * z x := by
  by_cases hz : z = 0
  · exact ⟨0, by simp only [norm_zero, zero_le_one], by simp only [hz, norm_zero,
      _root_.zero_apply, mul_zero, le_refl]⟩
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  obtain ⟨x, hx, hzx⟩ := z.exists_lt_apply_of_lt_opNorm (half_lt_self hn)
  by_cases hsign : 0 ≤ z x
  · refine ⟨x, hx.le, ?_⟩
    rw [Real.norm_eq_abs, abs_of_nonneg hsign] at hzx
    linarith only [hzx]
  · refine ⟨-x, (norm_neg x).trans_le hx.le, ?_⟩
    rw [Real.norm_eq_abs, abs_of_neg (lt_of_not_ge hsign)] at hzx
    rw [map_neg]
    linarith only [hzx]

-- Generic finite-sum AE identity, following the elementary induction in
-- Wiener.Analysis.LpDuality.DisjointIndicators.coeFn_finset_sum, extended to X.
private theorem coe_finite_lp_sum {α ι X : Type*} [MeasurableSpace α]
    [NormedAddCommGroup X] {q : ℝ≥0∞} {μ : Measure α}
    (s : Finset ι) (g : ι → Lp X q μ) :
    (∑ i ∈ s, g i : Lp X q μ) =ᵐ[μ] fun t => ∑ i ∈ s, g i t := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Lp.coeFn_zero X q μ
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (g i) (∑ j ∈ s, g j), ih] with t hadd hsum
    rw [hadd, Pi.add_apply, hsum, Finset.sum_insert hi]

private theorem finite_disjoint_indicator_norm {X ι : Type*} [Fintype ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b T : ℝ} (p : PParabolic.Exponent)
    (A : ι → Set (PParabolic.FunctionSpaces.Evolution.Time b T)) (hA : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Function.onFun Disjoint A)) (x : ι → X) (hx : ∀ i, ‖x i‖ ≤ 1) :
    ‖∑ i, indicatorConstLp p.q (hA i)
      (measure_ne_top (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) (A i)) (x i)‖ ≤
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b T).real univ ^ (1 / p.val) := by
  classical
  let μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b T
  let g (i : ι) := indicatorConstLp p.q (hA i) (measure_ne_top μ (A i)) (x i)
  have hall : ∀ᵐ t ∂μ, ∀ i, g i t = (A i).indicator (fun _ => x i) t := by
    apply ae_all_iff.mpr
    intro i
    exact indicatorConstLp_coeFn
  have hbound : ∀ᵐ t ∂μ, ‖(∑ i, g i : Lp X p.q μ) t‖ ≤ ‖Lp.const p.q μ (1 : ℝ) t‖ := by
    filter_upwards [coe_finite_lp_sum Finset.univ g, hall,
      Lp.coeFn_const (p := p.q) (μ := μ) (c := (1 : ℝ))] with t hsum ht hc
    rw [hsum, hc]
    simp only [Function.const_apply, norm_one]
    have heq : (∑ i, g i t) = ∑ i, (A i).indicator (fun _ => x i) t :=
      Finset.sum_congr rfl (fun i _ => ht i)
    rw [heq]
    by_cases he : ∃ i, t ∈ A i
    · obtain ⟨i, hi⟩ := he
      rw [Finset.sum_eq_single i]
      · simpa only [Set.indicator_of_mem hi] using hx i
      · intro j _ hji
        exact Set.indicator_of_notMem (fun hj => Set.disjoint_left.mp (hd hji) hj hi) _
      · intro hiuniv
        exact (hiuniv (Finset.mem_univ i)).elim
    · have hz : ∑ i, (A i).indicator (fun _ => x i) t = 0 :=
        Finset.sum_eq_zero fun i _ => Set.indicator_of_notMem (fun hi => he ⟨i, hi⟩) _
      rw [hz, norm_zero]
      exact zero_le_one
  have hn := Lp.norm_le_norm_of_ae_le hbound
  have hc : ‖Lp.const p.q μ (1 : ℝ)‖ = μ.real univ ^ (1 / p.val) := by
    rw [Lp.norm_const' p.q μ (1 : ℝ) p.q_ne_zero p.q_lt_top.ne, p.q_toReal, norm_one, one_mul]
  exact hn.trans_eq hc

private theorem finite_dual_measure_norm_sum {X ι : Type*} [Fintype ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b T : ℝ} (p : PParabolic.Exponent)
    (L : StrongDual ℝ (Lp X p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
    (ν : VectorMeasure (PParabolic.FunctionSpaces.Evolution.Time b T) (StrongDual ℝ X))
    (hν : ∀ (A : Set (PParabolic.FunctionSpaces.Evolution.Time b T)) (hA : MeasurableSet A) (x : X),
      ν A x = L (indicatorConstLp p.q hA
        (measure_ne_top (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) A) x))
    (A : ι → Set (PParabolic.FunctionSpaces.Evolution.Time b T)) (hA : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Function.onFun Disjoint A)) :
    ∑ i, ‖ν (A i)‖ ≤ 2 * ‖L‖ *
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T).real univ ^ (1 / p.val) := by
  classical
  choose x hx using fun i => exists_half_norm_positive_test (ν (A i))
  let μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b T
  let g i := indicatorConstLp p.q (hA i) (measure_ne_top μ (A i)) (x i)
  have hsum : ∑ i, ν (A i) (x i) = L (∑ i, g i) := by
    rw [map_sum]
    exact Finset.sum_congr rfl (fun i _ => hν (A i) (hA i) (x i))
  calc
    ∑ i, ‖ν (A i)‖ ≤ ∑ i, 2 * ν (A i) (x i) := Finset.sum_le_sum (fun i _ => (hx i).2)
    _ = 2 * L (∑ i, g i) := by rw [← Finset.mul_sum, hsum]
    _ ≤ 2 * ‖L (∑ i, g i)‖ := mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)
    _ ≤ 2 * (‖L‖ * ‖∑ i, g i‖) := mul_le_mul_of_nonneg_left (L.le_opNorm _) (by norm_num)
    _ ≤ 2 * (‖L‖ * μ.real univ ^ (1 / p.val)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (finite_disjoint_indicator_norm p A hA hd x
          (fun i => (hx i).1)) (norm_nonneg L)) (by norm_num)
    _ = 2 * ‖L‖ * μ.real univ ^ (1 / p.val) := (mul_assoc _ _ _).symm

private theorem variation_le_of_finite_partition_bound {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] (ν : VectorMeasure α E) (C : ℝ)
    (hbound : ∀ (P : Finset (Set α)),
      (∀ A ∈ P, MeasurableSet A) → (P : Set (Set α)).PairwiseDisjoint id →
        ∑ A ∈ P, ‖ν A‖ ≤ C) :
    ν.variation univ ≤ ENNReal.ofReal C := by
  classical
  by_contra hn
  obtain ⟨P, _hsub, hd, hP, hlt⟩ :=
    ν.exists_lt_sum_of_lt_variation MeasurableSet.univ (lt_of_not_ge hn)
  have heq : (∑ A ∈ P, ‖ν A‖ₑ) = ENNReal.ofReal (∑ A ∈ P, ‖ν A‖) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun A _ => norm_nonneg (ν A))]
    exact Finset.sum_congr rfl (fun A _ => (ofReal_norm (ν A)).symm)
  rw [heq] at hlt
  exact (not_lt_of_ge (ENNReal.ofReal_le_ofReal (hbound P hP hd))) hlt

private theorem exists_finite_variation_dual_measure {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b T : ℝ} (p : PParabolic.Exponent)
    (L : StrongDual ℝ (Lp X p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))) :
    ∃ ν : VectorMeasure (PParabolic.FunctionSpaces.Evolution.Time b T) (StrongDual ℝ X),
      (∀ (A : Set (PParabolic.FunctionSpaces.Evolution.Time b T)) (hA : MeasurableSet A) (x : X),
        ν A x = L (indicatorConstLp p.q hA
          (measure_ne_top (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) A) x)) ∧
      IsFiniteMeasure (VectorMeasure.variation (V := StrongDual ℝ X) ν) ∧ (VectorMeasure.variation (V := StrongDual ℝ X) ν) ≪ PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
  classical
  let μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b T
  obtain ⟨ν, hν, hnorm⟩ := exists_dual_vector_measure p L
  let C := 2 * ‖L‖ * μ.real univ ^ (1 / p.val)
  have hvar : (VectorMeasure.variation (V := StrongDual ℝ X) ν) univ ≤ ENNReal.ofReal C := by
    apply variation_le_of_finite_partition_bound (E := StrongDual ℝ X) ν C
    intro P hP hd
    have hsum := finite_dual_measure_norm_sum (ι := P) p L ν hν
      (fun A => A.val) (fun A => hP A.val A.property)
      (fun A B hab => hd A.property B.property (fun he => hab (Subtype.ext he)))
    rw [← Finset.sum_coe_sort P (fun A => ‖ν A‖)]
    exact hsum
  have hfinite : IsFiniteMeasure (VectorMeasure.variation (V := StrongDual ℝ X) ν) := ⟨lt_of_le_of_lt hvar ENNReal.ofReal_lt_top⟩
  have hzero (A : Set (PParabolic.FunctionSpaces.Evolution.Time b T)) (hA : MeasurableSet A) (hμA : μ A = 0) :
      (VectorMeasure.variation (V := StrongDual ℝ X) ν) A = 0 := by
    apply (VectorMeasure.variation_apply_eq_zero (V := StrongDual ℝ X) (μ := ν) hA).mpr
    intro B hBA hB
    have hμB : μ B = 0 := measure_mono_null hBA hμA
    have hh := hnorm B hB
    rw [measureReal_def, hμB, ENNReal.toReal_zero,
      Real.zero_rpow (one_div_ne_zero p.pos.ne'), mul_zero] at hh
    exact norm_eq_zero.mp (le_antisymm hh (norm_nonneg _))
  have hac : (VectorMeasure.variation (V := StrongDual ℝ X) ν) ≪ μ := by
    intro A hμA
    have hcover : μ (toMeasurable μ A) = 0 := by rw [measure_toMeasurable, hμA]
    exact measure_mono_null (subset_toMeasurable μ A)
      (hzero _ (measurableSet_toMeasurable μ A) hcover)
  exact ⟨ν, hν, hfinite, hac⟩

private theorem exists_scalar_variation_domination {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] (μ : Measure α) [IsFiniteMeasure μ]
    (ν : VectorMeasure α E) [IsFiniteMeasure ν.variation] (hac : ν.variation ≪ μ) :
    ∃ ρ : α → ℝ, Measurable ρ ∧ Integrable ρ μ ∧ (∀ t, 0 ≤ ρ t) ∧
      ∀ A : Set α, ‖ν A‖ ≤ ∫ t in A, ρ t ∂μ := by
  let ρ (t : α) := (ν.variation.rnDeriv μ t).toReal
  have hm : Measurable ρ := (Measure.measurable_rnDeriv ν.variation μ).ennreal_toReal
  have hi : Integrable ρ μ := by
    have hh := Measure.integrableOn_toReal_rnDeriv (μ := ν.variation) (ν := μ)
      (s := univ) (measure_ne_top ν.variation univ)
    simpa only [integrableOn_univ] using hh
  refine ⟨ρ, hm, hi, fun _ => ENNReal.toReal_nonneg, fun A => ?_⟩
  rw [Measure.setIntegral_toReal_rnDeriv hac A]
  exact VectorMeasure.norm_measure_le_variation (μ := ν)

-- Generalize the existing Mathlib indicator/rank-one identity from exponent2.
private theorem indicator_rankone {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b T : ℝ} (p : PParabolic.Exponent) (A : Set (PParabolic.FunctionSpaces.Evolution.Time b T)) (hA : MeasurableSet A) (x : X) :
    indicatorConstLp p.q hA (measure_ne_top (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) A) x =
      (ContinuousLinearMap.toSpanSingleton ℝ x).compLp
        (indicatorConstLp p.q hA (measure_ne_top (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) A) (1 : ℝ)) := by
  apply Lp.ext
  filter_upwards [indicatorConstLp_coeFn (p := p.q) (hs := hA)
    (hμs := measure_ne_top (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) A) (c := x),
    (ContinuousLinearMap.toSpanSingleton ℝ x).coeFn_compLp
      (indicatorConstLp p.q hA (measure_ne_top (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) A) (1 : ℝ)),
    indicatorConstLp_coeFn (p := p.q) (hs := hA)
      (hμs := measure_ne_top (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) A) (c := (1 : ℝ))] with t hx hc h1
  rw [hx, hc, h1]
  by_cases ht : t ∈ A
  · simp only [Set.indicator_of_mem ht, ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  · simp only [Set.indicator_of_notMem ht, map_zero]

private theorem isSeparable_dual_measure_range {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b T : ℝ} (p : PParabolic.Exponent)
    (L : StrongDual ℝ (Lp X p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
    (ν : VectorMeasure (PParabolic.FunctionSpaces.Evolution.Time b T) (StrongDual ℝ X))
    (hν : ∀ (A : Set (PParabolic.FunctionSpaces.Evolution.Time b T)) (hA : MeasurableSet A) (x : X),
      ν A x = L (indicatorConstLp p.q hA
        (measure_ne_top (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) A) x)) : IsSeparable (range ν) := by
  let μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b T
  let : Fact (p.q ≠ ∞) := ⟨p.q_lt_top.ne⟩
  let B : X →L[ℝ] Lp ℝ p.q μ →L[ℝ] Lp X p.q μ :=
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ X (ContinuousLinearMap.id ℝ ℝ)).compLpL₂ p.q μ
  let F : Lp ℝ p.q μ →L[ℝ] StrongDual ℝ X := (L.postcomp X).comp B.flip
  have hsep : IsSeparable (range F) := isSeparable_range F.continuous
  apply hsep.mono
  rintro z ⟨A, rfl⟩
  by_cases hA : MeasurableSet A
  · refine ⟨indicatorConstLp p.q hA (measure_ne_top μ A) (1 : ℝ), ?_⟩
    apply ContinuousLinearMap.ext
    intro x
    change L ((ContinuousLinearMap.toSpanSingleton ℝ x).compLp
      (indicatorConstLp p.q hA (measure_ne_top μ A) (1 : ℝ))) = ν A x
    rw [← indicator_rankone p A hA x]
    exact (hν A hA x).symm
  · exact ⟨0, by rw [ν.not_measurable hA, map_zero]⟩

-- Restrict the genuine whole vector measure to its closed linear range span.
private theorem vector_measure_in_closed_span {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : VectorMeasure α E) (S : Submodule ℝ E) (hS : ∀ A, ν A ∈ S) :
    ∃ η : VectorMeasure α S, ∀ A, (η A : E) = ν A := by
  let v (A : Set α) : S := ⟨ν A, hS A⟩
  have he : v ∅ = 0 := Subtype.ext ν.empty
  have hn (A) (hA : ¬MeasurableSet A) : v A = 0 := Subtype.ext (ν.not_measurable hA)
  have hc (f : ℕ → Set α) (hf : ∀ i, MeasurableSet (f i))
      (hd : Pairwise (Function.onFun Disjoint f)) : HasSum (fun i => v (f i)) (v (⋃ i, f i)) := by
    exact (Topology.IsEmbedding.subtypeVal.isInducing.hasSum_iff
      (g := S.subtype.toAddMonoidHom) (fun i => v (f i)) (v (⋃ i, f i))).mp (ν.m_iUnion hf hd)
  exact ⟨⟨v, he, fun A hA => hn A hA, fun f hf hd => hc f hf hd⟩, fun _ => rfl⟩

private theorem exists_density_of_separable_measure_range {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {b T : ℝ} (ν : VectorMeasure (PParabolic.FunctionSpaces.Evolution.Time b T) E)
    (hsep : IsSeparable (range ν)) (ρ : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (hρi : Integrable ρ (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) (hρn : ∀ t, 0 ≤ ρ t)
    (hρdom : ∀ A, ‖ν A‖ ≤ ∫ t in A, ρ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :
    ∃ g : PParabolic.FunctionSpaces.Evolution.Time b T → E,
      StronglyMeasurable g ∧ Integrable g (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      ∀ A, MeasurableSet A → ν A = ∫ t in A, g t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
  let μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b T
  let S := (Submodule.span ℝ (range ν)).topologicalClosure
  have hSclosed : IsClosed (S : Set E) := Submodule.isClosed_topologicalClosure _
  have hSsep : IsSeparable (S : Set E) := (hsep.span (R := ℝ)).closure
  let : SeparableSpace S := hSsep.separableSpace
  let : CompleteSpace S := hSclosed.completeSpace_coe
  have hmem (A) : ν A ∈ S := (Submodule.span ℝ (range ν)).le_topologicalClosure
    (Submodule.subset_span (mem_range_self A))
  obtain ⟨η, hη⟩ := vector_measure_in_closed_span ν S hmem
  have hSref := PParabolic.Analysis.Internal.inclusionInDoubleDual_surjective_closedSubmodule S hSclosed hE
  have hηdom (A) (_hA : MeasurableSet A) : ‖η A‖ ≤ ∫ t in A, ρ t ∂μ := by
    change ‖(η A : E)‖ ≤ _
    rw [hη]
    exact hρdom A
  obtain ⟨f, hfi, hfe, _hfnorm⟩ := DominatedVectorRN.exists_dominated_time_vector_density
    hSref b T η ρ hρi (Eventually.of_forall hρn) hηdom
  let g0 (t : PParabolic.FunctionSpaces.Evolution.Time b T) : E := S.subtypeL (f t)
  have hg0i : Integrable g0 μ := S.subtypeL.integrable_comp hfi
  let g := hg0i.aestronglyMeasurable.mk g0
  have hgm : StronglyMeasurable g := hg0i.aestronglyMeasurable.stronglyMeasurable_mk
  have hgae : g0 =ᵐ[μ] g := hg0i.aestronglyMeasurable.ae_eq_mk
  have hgi : Integrable g μ := hg0i.congr hgae
  refine ⟨g, hgm, hgi, fun A hA => ?_⟩
  calc
    ν A = S.subtypeL (η A) := (hη A).symm
    _ = S.subtypeL (∫ t in A, f t ∂μ) := congrArg S.subtypeL (hfe A hA)
    _ = ∫ t in A, g0 t ∂μ := (S.subtypeL.integral_comp_comm hfi.integrableOn).symm
    _ = ∫ t in A, g t ∂μ := integral_congr_ae (ae_restrict_of_ae hgae)

private theorem exists_integrable_dual_density {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {b T : ℝ} (p : PParabolic.Exponent)
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (L : StrongDual ℝ (Lp X p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))) :
    ∃ g : PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ X,
      StronglyMeasurable g ∧ Integrable g (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      ∀ (A : Set (PParabolic.FunctionSpaces.Evolution.Time b T)) (hA : MeasurableSet A) (x : X),
        L (indicatorConstLp p.q hA (measure_ne_top (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) A) x) =
          ∫ t in A, g t x ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
  let μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b T
  obtain ⟨ν, hν, hfinite, hac⟩ := exists_finite_variation_dual_measure p L
  let : IsFiniteMeasure (VectorMeasure.variation (V := StrongDual ℝ X) ν) := hfinite
  obtain ⟨ρ, _hρm, hρi, hρn, hρdom⟩ :=
    exists_scalar_variation_domination (E := StrongDual ℝ X) μ ν hac
  obtain ⟨g, hgm, hgi, hge⟩ := exists_density_of_separable_measure_range
    (E := StrongDual ℝ X) (dual_reflexivity hX) ν
    (isSeparable_dual_measure_range p L ν hν) ρ hρi hρn hρdom
  refine ⟨g, hgm, hgi, fun A hA x => ?_⟩
  rw [← hν A hA x, hge A hA]
  exact ((ContinuousLinearMap.apply ℝ ℝ x).integral_comp_comm hgi.integrableOn).symm

private theorem vector_pairing_simple {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {b T : ℝ} (p : PParabolic.Exponent)
    (L : StrongDual ℝ (Lp X p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
    (g : PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ X) (hg : Integrable g (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hset : ∀ (A : Set (PParabolic.FunctionSpaces.Evolution.Time b T)) (hA : MeasurableSet A) (x : X),
      L (indicatorConstLp p.q hA (measure_ne_top (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) A) x) =
        ∫ t in A, g t x ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
    (s : SimpleFunc (PParabolic.FunctionSpaces.Evolution.Time b T) X) :
    Integrable (fun t => g t (s t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      L ((s.memLp_of_isFiniteMeasure p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).toLp s) =
        ∫ t, g t (s t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
  let μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b T
  induction s using SimpleFunc.induction with
  | @const c A hA =>
    have he : (fun t => g t (((SimpleFunc.const _ c).piecewise A hA (SimpleFunc.const _ 0)) t)) =
        A.indicator (fun t => g t c) := by
      funext t
      by_cases ht : t ∈ A
      · simp only [SimpleFunc.piecewise_apply, if_pos ht, SimpleFunc.const_apply,
          Set.indicator_of_mem ht]
      · simp only [SimpleFunc.piecewise_apply, if_neg ht, SimpleFunc.const_apply,
          map_zero, Set.indicator_of_notMem ht]
    have hi : Integrable (fun t => g t c) μ :=
      (ContinuousLinearMap.apply ℝ ℝ c).integrable_comp hg
    refine ⟨he ▸ hi.indicator hA, ?_⟩
    have hLp : ((SimpleFunc.memLp_of_isFiniteMeasure
        ((SimpleFunc.const _ c).piecewise A hA (SimpleFunc.const _ 0)) p.q μ).toLp
        ((SimpleFunc.const _ c).piecewise A hA (SimpleFunc.const _ 0))) =
        indicatorConstLp p.q hA (measure_ne_top μ A) c := by
      apply Lp.ext
      filter_upwards [MemLp.coeFn_toLp (SimpleFunc.memLp_of_isFiniteMeasure
        ((SimpleFunc.const _ c).piecewise A hA (SimpleFunc.const _ 0)) p.q μ),
        indicatorConstLp_coeFn (p := p.q) (hs := hA) (hμs := measure_ne_top μ A) (c := c)]
        with t ht hc
      rw [ht, hc]
      by_cases hta : t ∈ A <;> simp [SimpleFunc.piecewise, hta]
    rw [hLp, hset A hA c, he, integral_indicator hA]
  | @add f h _hd hf hh =>
    have he : (fun t => g t ((f + h) t)) = (fun t => g t (f t)) + (fun t => g t (h t)) := by
      funext t
      exact (g t).map_add (f t) (h t)
    refine ⟨he.symm ▸ hf.1.add hh.1, ?_⟩
    have hLp : ((f + h).memLp_of_isFiniteMeasure p.q μ).toLp (f + h) =
        (f.memLp_of_isFiniteMeasure p.q μ).toLp f + (h.memLp_of_isFiniteMeasure p.q μ).toLp h :=
      MemLp.toLp_add _ _
    rw [hLp, map_add, hf.2, hh.2, he]
    exact (integral_add hf.1 hh.1).symm

private theorem simple_direction_scalar_density {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {b T : ℝ} (p : PParabolic.Exponent)
    (L : StrongDual ℝ (Lp X p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
    (g : PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ X) (hgm : StronglyMeasurable g)
    (hg : Integrable g (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hset : ∀ (A : Set (PParabolic.FunctionSpaces.Evolution.Time b T)) (hA : MeasurableSet A) (x : X),
      L (indicatorConstLp p.q hA (measure_ne_top (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) A) x) =
        ∫ t in A, g t x ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
    (s : SimpleFunc (PParabolic.FunctionSpaces.Evolution.Time b T) X) (hs : ∀ t, ‖s t‖ ≤ 1) :
    MemLp (fun t => g t (s t)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      eLpNorm (fun t => g t (s t)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ ENNReal.ofReal ‖L‖ := by
  let μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b T
  let v : Lp X ∞ μ := (s.memLp_top μ).toLp s
  let B : ℝ →L[ℝ] X →L[ℝ] X := ContinuousLinearMap.lsmul ℝ ℝ
  let I : Lp ℝ p.q μ →L[ℝ] Lp X p.q μ := (B.holderL μ p.q ∞ p.q).flip v
  have hI (h : Lp ℝ p.q μ) : I h =ᵐ[μ] fun t => h t • s t := by
    filter_upwards [B.coeFn_holder (r := p.q) h v, MemLp.coeFn_toLp (s.memLp_top μ)] with t ht hv
    exact ht.trans (congrArg (fun z => h t • z) hv)
  have hnorm (h : Lp ℝ p.q μ) : ‖I h‖ ≤ ‖h‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hI h] with t ht
    rw [ht, norm_smul]
    exact (mul_le_mul_of_nonneg_left (hs t) (norm_nonneg (h t))).trans_eq (mul_one _)
  have hInorm : ‖I‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound I zero_le_one
    intro h
    simpa only [one_mul] using hnorm h
  let K := L.comp I
  have hκm : StronglyMeasurable (fun t => g t (s t)) :=
    (ContinuousLinearMap.id ℝ (StrongDual ℝ X)).continuous₂.comp_stronglyMeasurable (hgm.prodMk s.stronglyMeasurable)
  have hκi : Integrable (fun t => g t (s t)) μ :=
    hg.norm.mono' hκm.aestronglyMeasurable (Eventually.of_forall (fun t =>
      ((g t).le_opNorm (s t)).trans
        ((mul_le_mul_of_nonneg_left (hs t) (norm_nonneg (g t))).trans_eq (mul_one _))))
  have hKset (A) (hA : MeasurableSet A) :
      K (indicatorConstLp p.q hA (measure_ne_top μ A) (1 : ℝ)) = ∫ t in A, g t (s t) ∂μ := by
    let u := s.restrict A
    have hU : I (indicatorConstLp p.q hA (measure_ne_top μ A) (1 : ℝ)) =
        (u.memLp_of_isFiniteMeasure p.q μ).toLp u := by
      apply Lp.ext
      filter_upwards [hI (indicatorConstLp p.q hA (measure_ne_top μ A) (1 : ℝ)),
        indicatorConstLp_coeFn (p := p.q) (hs := hA) (hμs := measure_ne_top μ A) (c := (1 : ℝ)),
        MemLp.coeFn_toLp (u.memLp_of_isFiniteMeasure p.q μ)] with t hi h1 hu
      rw [hi, h1, hu]
      change _ = (s.restrict A) t
      rw [s.restrict_apply hA]
      by_cases ht : t ∈ A
      · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, one_smul]
      · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, zero_smul]
    change L (I _) = _
    rw [hU, (vector_pairing_simple p L g hg hset u).2, ← integral_indicator hA]
    apply integral_congr_ae
    exact Eventually.of_forall (fun t => by
      change g t ((s.restrict A) t) = _
      rw [s.restrict_apply hA]
      by_cases ht : t ∈ A <;> simp [ht])
  obtain ⟨hm, hb⟩ := PParabolic.Analysis.Internal.LpDuality.conjugate_memLp_of_indicator_pairing p K
    (fun t => g t (s t)) hκm.measurable hκi hKset
  refine ⟨hm, hb.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  exact (ContinuousLinearMap.opNorm_comp_le L I).trans
    ((mul_le_mul_of_nonneg_left hInorm (norm_nonneg L)).trans_eq (mul_one _))

private theorem exists_approximate_positive_unit_test {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (z : StrongDual ℝ X)
    (ε : ℝ) (hε : 0 < ε) : ∃ x : X, ‖x‖ ≤ 1 ∧ ‖z‖ ≤ z x + ε := by
  obtain ⟨x, hx, hz⟩ := z.exists_lt_apply_of_lt_opNorm (sub_lt_self ‖z‖ hε)
  by_cases hsign : 0 ≤ z x
  · refine ⟨x, hx.le, ?_⟩
    rw [Real.norm_eq_abs, abs_of_nonneg hsign] at hz
    linarith only [hz]
  · refine ⟨-x, (norm_neg x).trans_le hx.le, ?_⟩
    rw [Real.norm_eq_abs, abs_of_neg (lt_of_not_ge hsign)] at hz
    rw [map_neg]
    linarith only [hz]

-- Norming directions are finite simple functions. Scalar conjugate estimates
-- have coefficient1, then Fatou gives the original full dual norm sharply.
private theorem dual_density_memLp {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {b T : ℝ} (p : PParabolic.Exponent)
    (L : StrongDual ℝ (Lp X p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
    (g : PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ X) (hgm : StronglyMeasurable g)
    (hg : Integrable g (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hset : ∀ (A : Set (PParabolic.FunctionSpaces.Evolution.Time b T)) (hA : MeasurableSet A) (x : X),
      L (indicatorConstLp p.q hA (measure_ne_top (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) A) x) =
        ∫ t in A, g t x ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :
    MemLp g p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      eLpNorm g p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ ENNReal.ofReal ‖L‖ := by
  let μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b T
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n) : 0 < ε n := one_div_pos.mpr (by positivity)
  choose pick hpick using fun (n : ℕ) (z : StrongDual ℝ X) =>
    exists_approximate_positive_unit_test z (ε n) (hε n)
  let a := hgm.approx
  let s (n : ℕ) : SimpleFunc (PParabolic.FunctionSpaces.Evolution.Time b T) X := (a n).map (pick n)
  have hs (n t) : ‖s n t‖ ≤ 1 := (hpick n (a n t)).1
  let f (n : ℕ) (t : PParabolic.FunctionSpaces.Evolution.Time b T) : ℝ := g t (s n t)
  have hf (n) := simple_direction_scalar_density p L g hgm hg hset (s n) (hs n)
  have ht (t) : Tendsto (fun n => f n t) atTop (𝓝 ‖g t‖) := by
    have ha : Tendsto (fun n => ‖g t - a n t‖) atTop (𝓝 0) := by
      simpa only [sub_self, norm_zero] using
        ((tendsto_const_nhds (x := g t)).sub (hgm.tendsto_approx t)).norm
    have he : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hlim : Tendsto (fun n => 2 * ‖g t - a n t‖ + ε n) atTop (𝓝 0) := by
      simpa only [mul_zero, zero_add] using (ha.const_mul 2).add he
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hlim
    have hu : f n t ≤ ‖g t‖ := by
      calc
        f n t ≤ |f n t| := le_abs_self _
        _ ≤ ‖g t‖ * ‖s n t‖ := (g t).le_opNorm (s n t)
        _ ≤ ‖g t‖ * 1 := mul_le_mul_of_nonneg_left (hs n t) (norm_nonneg _)
        _ = ‖g t‖ := mul_one _
    have htri : ‖g t‖ ≤ ‖g t - a n t‖ + ‖a n t‖ := by
      calc
        ‖g t‖ = ‖(g t - a n t) + a n t‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    have hp : ‖a n t‖ ≤ (a n t) (s n t) + ε n := (hpick n (a n t)).2
    have hdist : |(a n t) (s n t) - g t (s n t)| ≤ ‖g t - a n t‖ := by
      calc
        |(a n t) (s n t) - g t (s n t)| = ‖(a n t - g t) (s n t)‖ := rfl
        _ ≤ ‖a n t - g t‖ * ‖s n t‖ := (a n t - g t).le_opNorm _
        _ ≤ ‖a n t - g t‖ * 1 := mul_le_mul_of_nonneg_left (hs n t) (norm_nonneg _)
        _ = ‖g t - a n t‖ := by rw [mul_one, norm_sub_rev]
    have hclose : (a n t) (s n t) - f n t ≤ ‖g t - a n t‖ :=
      (le_abs_self _).trans hdist
    rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hu)]
    linarith only [htri, hp, hclose]
  have hb : eLpNorm (fun t => ‖g t‖) p.dual.q μ ≤ ENNReal.ofReal ‖L‖ :=
    Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall (fun n => (hf n).2))
      (fun n => (hf n).1.aestronglyMeasurable) hgm.aestronglyMeasurable.norm (Eventually.of_forall ht)
  rw [eLpNorm_norm _ hgm.aestronglyMeasurable] at hb
  exact ⟨(memLp_iff_eLpNorm_of_ne_zero p.dual.q_ne_zero).2 (hb.trans_lt ENNReal.ofReal_lt_top), hb⟩

private theorem exists_dual_Lp_density {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {b T : ℝ} (p : PParabolic.Exponent)
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (L : StrongDual ℝ (Lp X p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))) :
    ∃ g : Lp (StrongDual ℝ X) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
      (∀ (A : Set (PParabolic.FunctionSpaces.Evolution.Time b T)) (hA : MeasurableSet A) (x : X),
        L (indicatorConstLp p.q hA (measure_ne_top (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) A) x) =
          ∫ t in A, g t x ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧ ‖g‖ ≤ ‖L‖ := by
  obtain ⟨g, hgm, hgi, hset⟩ := exists_integrable_dual_density p hX L
  obtain ⟨hm, hb⟩ := dual_density_memLp p L g hgm hgi hset
  let v := hm.toLp g
  refine ⟨v, fun A hA x => ?_, ?_⟩
  · rw [hset A hA x]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (MemLp.coeFn_toLp hm)] with t ht
    exact congrArg (fun z : StrongDual ℝ X => z x) ht.symm
  · calc
      ‖v‖ = (eLpNorm g p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).toReal := Lp.norm_toLp g hm
      _ ≤ (ENNReal.ofReal ‖L‖).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
      _ = ‖L‖ := ENNReal.toReal_ofReal (norm_nonneg L)

-- Simple-function density extends the strong
-- X*-valued indicator density to every original continuous linear functional.
private theorem pairing_surjective_of_indicator_densities {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b T : ℝ} (p : PParabolic.Exponent)
    (hD : ∀ L : StrongDual ℝ (Lp X p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)),
      ∃ g : Lp (StrongDual ℝ X) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
        ∀ (A : Set (PParabolic.FunctionSpaces.Evolution.Time b T)) (hA : MeasurableSet A) (x : X),
          L (indicatorConstLp p.q hA
            (measure_ne_top (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) A) x) =
              ∫ t in A, g t x ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :
    Function.Surjective
      ((NormedSpace.inclusionInDoubleDual ℝ X).flip.lpPairing
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) p.dual.q p.q) := by
  intro L
  obtain ⟨g, hg⟩ := hD L
  let Q := (NormedSpace.inclusionInDoubleDual ℝ X).flip.lpPairing
    (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) p.dual.q p.q g
  refine ⟨g, ?_⟩
  apply ContinuousLinearMap.ext
  intro u
  change Q u = L u
  apply Lp.induction p.q_lt_top.ne (fun u => Q u = L u) ?_ ?_ ?_ u
  · intro c A hA hμA
    change Q (indicatorConstLp p.q hA hμA.ne c) = L (indicatorConstLp p.q hA hμA.ne c)
    rw [hg A hA c]
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    rw [← integral_indicator hA]
    apply integral_congr_ae
    filter_upwards [indicatorConstLp_coeFn (p := p.q) (hs := hA)
      (hμs := measure_ne_top (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) A) (c := c)] with t ht
    change g t (indicatorConstLp p.q hA hμA.ne c t) = A.indicator (fun t => g t c) t
    rw [ht]
    by_cases htA : t ∈ A
    · rw [Set.indicator_of_mem htA, Set.indicator_of_mem htA]
    · rw [Set.indicator_of_notMem htA, map_zero, Set.indicator_of_notMem htA]
  · intro f h _hf _hh _hd hf hh
    rw [map_add, map_add, hf, hh]
  · exact isClosed_eq Q.continuous L.continuous

-- Exact extraction assembly. The source theorem below supplies the proved
-- actual Lp reflexivity, preserving the original incoming norm liminf.
private theorem extraction_from_actual_lp_reflexivity {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {b T : ℝ} (p : PParabolic.Exponent)
    (hLp : Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (Lp X p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))))
    (u : ℕ → Lp X p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hbound : ∃ C : ℝ, ∀ k, ‖u k‖ ≤ C) :
    ∃ v : Lp X p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T), ∃ σ : ℕ → ℕ, StrictMono σ ∧
      StronglyMeasurable (v : PParabolic.FunctionSpaces.Evolution.Time b T → X) ∧
      (∀ L : StrongDual ℝ (Lp X p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)),
        Tendsto (fun k => L (u (σ k))) atTop (𝓝 (L v))) ∧
      ‖v‖ ≤ liminf (fun k => ‖u k‖) atTop := by
  obtain ⟨v, σ, hσ, hv, hn⟩ := PParabolic.Analysis.Internal.BochnerFoundations.exists_reflexive_weak_subsequence hLp u hbound
  exact ⟨v, σ, hσ, Lp.stronglyMeasurable v, hv, hn⟩


private theorem source_pairing_surjective {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {b T : ℝ} (p : PParabolic.Exponent)
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)) :
    Function.Surjective ((NormedSpace.inclusionInDoubleDual ℝ X).flip.lpPairing
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) p.dual.q p.q) := by
  apply pairing_surjective_of_indicator_densities p
  intro L
  obtain ⟨g, hg, _hn⟩ := exists_dual_Lp_density p hX L
  exact ⟨g, hg⟩

private theorem source_pairing_at_conjugate_index {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {b T : ℝ} (_hbt : b < T) (r s : PParabolic.Exponent) (hrs : r = s.dual)
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)) :
    let _ : ENNReal.HolderConjugate r.q s.q := by rw [hrs]; exact s.holder_conjugate.symm
    Function.Surjective (ContinuousLinearMap.lpPairing (𝕜 := ℝ)
      (E := StrongDual ℝ X) (F := X) (G := ℝ)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) r.q s.q (ContinuousLinearMap.id ℝ (StrongDual ℝ X))) := by
  subst r
  have h := source_pairing_surjective (b := b) (T := T) s hX
  have hflip : (NormedSpace.inclusionInDoubleDual ℝ X).flip =
      ContinuousLinearMap.id ℝ (StrongDual ℝ X) := by
    ext Z x
    rfl
  simpa only [hflip] using h

theorem _root_.PParabolic.FunctionSpaces.Internal.BochnerFoundations.time_bochner_bidualevaluation_surjective {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {b T : ℝ} (hbt : b < T) (p : PParabolic.Exponent)
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)) :
    Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (Lp X p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))) := by
  have hpair := Wiener.BochnerFoundations.source_pairing_surjective (b := b) (T := T) p hX
  apply Wiener.BochnerFoundations.reflexivity_of_pairing_surjectivity p hX hpair
  exact Wiener.BochnerFoundations.source_pairing_at_conjugate_index (X := StrongDual ℝ X) hbt p p.dual
    (PParabolic.Exponent.dual_dual p).symm (Wiener.BochnerFoundations.dual_reflexivity hX)

theorem _root_.PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_time_bochner_weak_subsequence {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {b T : ℝ} (hbt : b < T) (p : PParabolic.Exponent)
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (u : ℕ → Lp X p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hbound : ∃ C : ℝ, ∀ k, ‖u k‖ ≤ C) :
    ∃ v : Lp X p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T), ∃ σ : ℕ → ℕ, StrictMono σ ∧
      StronglyMeasurable (v : PParabolic.FunctionSpaces.Evolution.Time b T → X) ∧
      (∀ L : StrongDual ℝ (Lp X p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)),
        Tendsto (fun k => L (u (σ k))) atTop (𝓝 (L v))) ∧
      ‖v‖ ≤ liminf (fun k => ‖u k‖) atTop := by
  exact Wiener.BochnerFoundations.extraction_from_actual_lp_reflexivity p
    (PParabolic.FunctionSpaces.Internal.BochnerFoundations.time_bochner_bidualevaluation_surjective hbt p hX) u hbound

end Wiener.BochnerFoundations
end

noncomputable section
section
open Lean Elab Command
run_cmd do
  let nameOfDotted := fun (s : String) =>
    s.splitOn "." |>.foldl (fun n c =>
      if c.all Char.isDigit then Name.num n c.toNat! else Name.str n c) .anonymous
  let aliases : List (String × String) := [
    ("_private.PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.TimeReflexivity.0.Wiener.BochnerFoundations.DominatedVectorRN.aestronglyMeasurable_of_dense_dual", "PParabolic.FunctionSpaces.Internal.BochnerFoundations.DominatedVectorRN.aestronglyMeasurable_of_dense_dual"),
    ("_private.PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.TimeReflexivity.0.Wiener.BochnerFoundations.DominatedVectorRN.exists_density_of_dual_separable", "PParabolic.FunctionSpaces.Internal.BochnerFoundations.DominatedVectorRN.exists_density_of_dual_separable"),
    ("_private.PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.TimeReflexivity.0.Wiener.BochnerFoundations.DominatedVectorRN.exists_dominated_time_vector_density", "PParabolic.FunctionSpaces.Internal.BochnerFoundations.DominatedVectorRN.exists_dominated_time_vector_density"),
    ("_private.PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.TimeReflexivity.0.Wiener.BochnerFoundations.DominatedVectorRN.norm_eq_iSup_dense_dual", "PParabolic.FunctionSpaces.Internal.BochnerFoundations.DominatedVectorRN.norm_eq_iSup_dense_dual"),
    ("_private.PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.TimeReflexivity.0.Wiener.BochnerFoundations.DominatedVectorRN.norm_le_of_dense_dual", "PParabolic.FunctionSpaces.Internal.BochnerFoundations.DominatedVectorRN.norm_le_of_dense_dual"),
    ("_private.PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.TimeReflexivity.0.Wiener.BochnerFoundations.DominatedVectorRN.pointwise_reconstruction", "PParabolic.FunctionSpaces.Internal.BochnerFoundations.DominatedVectorRN.pointwise_reconstruction"),
    ("_private.PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.TimeReflexivity.0.Wiener.BochnerFoundations.DominatedVectorRN.scalar_densities", "PParabolic.FunctionSpaces.Internal.BochnerFoundations.DominatedVectorRN.scalar_densities"),
    ("_private.PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.TimeReflexivity.0.Wiener.BochnerFoundations.coe_finite_lp_sum", "PParabolic.FunctionSpaces.Internal.BochnerFoundations.coe_finite_lp_sum"),
    ("_private.PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.TimeReflexivity.0.Wiener.BochnerFoundations.dual_density_memLp", "PParabolic.FunctionSpaces.Internal.BochnerFoundations.dual_density_memLp"),
    ("_private.PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.TimeReflexivity.0.Wiener.BochnerFoundations.dual_reflexivity", "PParabolic.FunctionSpaces.Internal.BochnerFoundations.dual_reflexivity"),
    ("_private.PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.TimeReflexivity.0.Wiener.BochnerFoundations.exists_approximate_positive_unit_test", "PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_approximate_positive_unit_test"),
    ("_private.PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.TimeReflexivity.0.Wiener.BochnerFoundations.exists_density_of_separable_measure_range", "PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_density_of_separable_measure_range"),
    ("_private.PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.TimeReflexivity.0.Wiener.BochnerFoundations.exists_dual_Lp_density", "PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_dual_Lp_density"),
    ("_private.PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.TimeReflexivity.0.Wiener.BochnerFoundations.exists_dual_vector_measure", "PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_dual_vector_measure"),
    ("_private.PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.TimeReflexivity.0.Wiener.BochnerFoundations.exists_finite_variation_dual_measure", "PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_finite_variation_dual_measure"),
    ("_private.PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.TimeReflexivity.0.Wiener.BochnerFoundations.exists_half_norm_positive_test", "PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_half_norm_positive_test"),
    ("_private.PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.TimeReflexivity.0.Wiener.BochnerFoundations.exists_indicator_dual_value", "PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_indicator_dual_value"),
    ("_private.PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.TimeReflexivity.0.Wiener.BochnerFoundations.exists_integrable_dual_density", "PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_integrable_dual_density"),
    ("_private.PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.TimeReflexivity.0.Wiener.BochnerFoundations.exists_scalar_variation_domination", "PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_scalar_variation_domination"),
    ("_private.PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.TimeReflexivity.0.Wiener.BochnerFoundations.finite_disjoint_indicator_norm", "PParabolic.FunctionSpaces.Internal.BochnerFoundations.finite_disjoint_indicator_norm"),
    ("_private.PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.TimeReflexivity.0.Wiener.BochnerFoundations.finite_dual_measure_norm_sum", "PParabolic.FunctionSpaces.Internal.BochnerFoundations.finite_dual_measure_norm_sum"),
    ("_private.PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.TimeReflexivity.0.Wiener.BochnerFoundations.indicator_rankone", "PParabolic.FunctionSpaces.Internal.BochnerFoundations.indicator_rankone"),
    ("_private.PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.TimeReflexivity.0.Wiener.BochnerFoundations.instHolderConjugateQDual", "PParabolic.FunctionSpaces.Internal.BochnerFoundations.instHolderConjugateQDual"),
    ("_private.PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.TimeReflexivity.0.Wiener.BochnerFoundations.instHolderConjugateQDual_1", "PParabolic.FunctionSpaces.Internal.BochnerFoundations.instHolderConjugateQDual_1"),
    ("_private.PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.TimeReflexivity.0.Wiener.BochnerFoundations.isSeparable_dual_measure_range", "PParabolic.FunctionSpaces.Internal.BochnerFoundations.isSeparable_dual_measure_range"),
    ("_private.PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.TimeReflexivity.0.Wiener.BochnerFoundations.separableSpace_strongDual", "PParabolic.FunctionSpaces.Internal.BochnerFoundations.separableSpace_strongDual"),
    ("_private.PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.TimeReflexivity.0.Wiener.BochnerFoundations.simple_direction_scalar_density", "PParabolic.FunctionSpaces.Internal.BochnerFoundations.simple_direction_scalar_density"),
    ("_private.PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.TimeReflexivity.0.Wiener.BochnerFoundations.variation_le_of_finite_partition_bound", "PParabolic.FunctionSpaces.Internal.BochnerFoundations.variation_le_of_finite_partition_bound"),
    ("_private.PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.TimeReflexivity.0.Wiener.BochnerFoundations.vector_measure_in_closed_span", "PParabolic.FunctionSpaces.Internal.BochnerFoundations.vector_measure_in_closed_span"),
    ("_private.PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.TimeReflexivity.0.Wiener.BochnerFoundations.vector_pairing_simple", "PParabolic.FunctionSpaces.Internal.BochnerFoundations.vector_pairing_simple"),
]
  for (oldDotted, newDotted) in aliases do
    let oldName := nameOfDotted oldDotted
    let newName := nameOfDotted newDotted
    let info ← getConstInfo oldName
    let value := mkConst oldName (info.levelParams.map Level.param)
    liftCoreM do
      addAndCompile <| Declaration.thmDecl {
        name := newName
        levelParams := info.levelParams
        type := info.type
        value := value
      }
attribute [instance 900] PParabolic.FunctionSpaces.Internal.BochnerFoundations.instHolderConjugateQDual
attribute [instance 900] PParabolic.FunctionSpaces.Internal.BochnerFoundations.instHolderConjugateQDual_1
end
section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology
namespace PParabolic.FunctionSpaces.Internal.BochnerFoundations
/-- The canonical pairing between the dual-valued and primal-valued `Lp`
spaces. -/
@[expose] noncomputable def dualLpPairing {α X : Type*} [MeasurableSpace α]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : PParabolic.Exponent) (μ : Measure α) :
    Lp (StrongDual ℝ X) p.dual.q μ →L[ℝ] StrongDual ℝ (Lp X p.q μ) := by
  let _ : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  exact (NormedSpace.inclusionInDoubleDual ℝ X).flip.lpPairing μ p.dual.q p.q

end PParabolic.FunctionSpaces.Internal.BochnerFoundations
end

section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
attribute [local instance 1100] PParabolic.FunctionSpaces.Internal.BochnerFoundations.instHolderConjugateQDual
attribute [local instance 1100] PParabolic.FunctionSpaces.Internal.BochnerFoundations.instHolderConjugateQDual_1
namespace PParabolic.FunctionSpaces.Internal.BochnerFoundations
/-- Indicator-test pairing identities extend to all of Lp on the finite ray. -/
theorem ray_finite_pairing_surjective_of_indicator_densities {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b T : ℝ} (p : PParabolic.Exponent)
    (hD : ∀ L : StrongDual ℝ (Lp X p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)),
      ∃ g : Lp (StrongDual ℝ X) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
        (∀ (A : Set (PParabolic.FunctionSpaces.Evolution.Time b T)) (hA : MeasurableSet A) (x : X),
          L (indicatorConstLp p.q hA
            (measure_ne_top (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) A) x) =
              ∫ t in A, g t x ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
        ‖g‖ ≤ ‖L‖) :
    ∀ L : StrongDual ℝ (Lp X p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)),
      ∃ g : Lp (StrongDual ℝ X) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
        ((NormedSpace.inclusionInDoubleDual ℝ X).flip.lpPairing
          (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) p.dual.q p.q g = L) ∧
        ‖g‖ ≤ ‖L‖ := by
  intro L
  obtain ⟨g, hg, hnorm⟩ := hD L
  let Q := (NormedSpace.inclusionInDoubleDual ℝ X).flip.lpPairing
    (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) p.dual.q p.q g
  refine ⟨g, ?_, hnorm⟩
  apply ContinuousLinearMap.ext
  intro u
  change Q u = L u
  apply Lp.induction p.q_lt_top.ne (fun u => Q u = L u) ?_ ?_ ?_ u
  · intro c A hA hμA
    change Q (indicatorConstLp p.q hA hμA.ne c) = L (indicatorConstLp p.q hA hμA.ne c)
    rw [hg A hA c]
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    rw [← integral_indicator hA]
    apply integral_congr_ae
    filter_upwards [indicatorConstLp_coeFn (p := p.q) (hs := hA)
      (hμs := measure_ne_top (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) A) (c := c)] with t ht
    change g t (indicatorConstLp p.q hA hμA.ne c t) = A.indicator (fun t => g t c) t
    rw [ht]
    by_cases htA : t ∈ A
    · rw [Set.indicator_of_mem htA, Set.indicator_of_mem htA]
    · rw [Set.indicator_of_notMem htA, map_zero, Set.indicator_of_notMem htA]
  · intro f h _hf _hh _hd hf hh
    rw [map_add, map_add, hf, hh]
  · exact isClosed_eq Q.continuous L.continuous


end PParabolic.FunctionSpaces.Internal.BochnerFoundations
end

section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
attribute [local instance 1100] PParabolic.FunctionSpaces.Internal.BochnerFoundations.instHolderConjugateQDual
attribute [local instance 1100] PParabolic.FunctionSpaces.Internal.BochnerFoundations.instHolderConjugateQDual_1
namespace PParabolic.FunctionSpaces.Internal.BochnerFoundations
/-- Reflexivity supplies the indicator densities for the finite-ray pairing representation. -/
theorem ray_finite_source_pairing_surjective {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {b T : ℝ} (p : PParabolic.Exponent)
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (L : StrongDual ℝ (Lp X p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))) :
    ∃ g : Lp (StrongDual ℝ X) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
      ((NormedSpace.inclusionInDoubleDual ℝ X).flip.lpPairing
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) p.dual.q p.q g = L) ∧
      ‖g‖ ≤ ‖L‖ := by
  apply PParabolic.FunctionSpaces.Internal.BochnerFoundations.ray_finite_pairing_surjective_of_indicator_densities p
  intro L
  obtain ⟨g, hg, hn⟩ := exists_dual_Lp_density p hX L
  exact ⟨g, hg, hn⟩

end PParabolic.FunctionSpaces.Internal.BochnerFoundations
end

section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
namespace PParabolic.FunctionSpaces.Internal.BochnerFoundations
/--
Every continuous functional on the finite interval Bochner space has a
canonical dual-density representation with the sharp upper norm bound.
-/
theorem exists_time_dual_density_norm_le
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (p : PParabolic.Exponent) {b T : ℝ}
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (L : StrongDual ℝ
      (Lp X p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))) :
    ∃ d : Lp (StrongDual ℝ X) p.dual.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
      (let _ : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
       (NormedSpace.inclusionInDoubleDual ℝ X).flip.lpPairing
          (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) p.dual.q p.q d = L) ∧
      ‖d‖ ≤ ‖L‖ := by
  exact PParabolic.FunctionSpaces.Internal.BochnerFoundations.ray_finite_source_pairing_surjective p hX L

end PParabolic.FunctionSpaces.Internal.BochnerFoundations
end

section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
namespace PParabolic.FunctionSpaces.Internal.BochnerFoundations
/--
The canonical dual pairing determines its density almost everywhere for every
finite measure, without a separability assumption on the Banach space.
-/
theorem dualLpPairing_injective_of_isFiniteMeasure
    {α X : Type*} [MeasurableSpace α]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {μ : Measure α} [IsFiniteMeasure μ]
    (p : PParabolic.Exponent) :
    Function.Injective
      (fun d : Lp (StrongDual ℝ X) p.dual.q μ =>
        let _ : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
        (NormedSpace.inclusionInDoubleDual ℝ X).flip.lpPairing μ p.dual.q p.q d) := by
  intro d e heq
  let _ : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have hd : Integrable (d : α → StrongDual ℝ X) μ :=
    (Lp.memLp d).integrable p.dual.q_one_lt.le
  have he : Integrable (e : α → StrongDual ℝ X) μ :=
    (Lp.memLp e).integrable p.dual.q_one_lt.le
  apply Lp.ext
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ hd he
  intro A hA _hμA
  apply ContinuousLinearMap.ext
  intro x
  change (ContinuousLinearMap.apply ℝ ℝ x) (∫ t in A, d t ∂μ) =
    (ContinuousLinearMap.apply ℝ ℝ x) (∫ t in A, e t ∂μ)
  rw [← (ContinuousLinearMap.apply ℝ ℝ x).integral_comp_comm hd.integrableOn,
      ← (ContinuousLinearMap.apply ℝ ℝ x).integral_comp_comm he.integrableOn]
  have h := congrArg (fun F : StrongDual ℝ (Lp X p.q μ) =>
    F (indicatorConstLp p.q hA (measure_ne_top μ A) x)) heq
  simp only [ContinuousLinearMap.lpPairing_eq_integral] at h
  have hid (f : Lp (StrongDual ℝ X) p.dual.q μ) :
      (∫ t, ((NormedSpace.inclusionInDoubleDual ℝ X).flip (f t))
        (indicatorConstLp p.q hA (measure_ne_top μ A) x t) ∂μ) =
      ∫ t in A, f t x ∂μ := by
    rw [← integral_indicator hA]
    apply integral_congr_ae
    filter_upwards [indicatorConstLp_coeFn (p := p.q) (hs := hA)
      (hμs := measure_ne_top μ A) (c := x)] with t ht
    change f t (indicatorConstLp p.q hA (measure_ne_top μ A) x t) = _
    rw [ht]
    by_cases htA : t ∈ A <;> simp [htA]
  exact (hid d).symm.trans (h.trans (hid e))

end PParabolic.FunctionSpaces.Internal.BochnerFoundations
end
end
