/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Minimization property for the Poisson solution. -/
module
import PParabolic.Analysis.Exponent
import PParabolic.Analysis.Euclidean
import PParabolic.Analysis.LipschitzBoundary
import PParabolic.FunctionSpaces.Sobolev.SobolevWitness
public import PParabolic.Elliptic.EllipticBoundaryCaps
import Mathlib.Analysis.Calculus.ContDiff.Defs
import PParabolic.Dirichlet.Comparison.ContinuousDirichlet.PoissonConstruction
import PParabolic.Obstacle.Resolutivity.Dirichlet.FullRangeRegularity
import PParabolic.Elliptic.BoxUnion.UsePoissonMinimizer
import PParabolic.Elliptic.BoxUnion.UsePoissonTime
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section

open Set MeasureTheory Wiener Wiener.Comparison
open scoped Topology ContDiff

namespace Wiener.Resolutivity.Dirichlet

/-- Apply the minimizer, its actual bounded translate, and full-range
regularity to the given domain and smooth datum. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.db_dc25_poisson_minimizer {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hDl : PParabolic.Analysis.HasLipschitzBoundary D) (g : PParabolic.Space n → ℝ)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ∃ b : PParabolic.FunctionSpaces.W1pFunction D p.q,
      PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D g b ∧
      PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D hD hDb hDl b ∧
      ∃ M : ℝ, 0 ≤ M ∧
        (∀ᵐ x ∂volume.restrict D, |b.toFun x| ≤ M) ∧
        ∃ f : PParabolic.Space n × ℝ → ℝ,
          f =ᵐ[volume.restrict (D ×ˢ (univ : Set ℝ))]
              (fun z => b.toFun z.1-z.2) ∧
          ContinuousOn f (D ×ˢ (univ : Set ℝ)) ∧
          ∃ t0 : ℝ, t0 ∈ Ioo (-1 : ℝ) 1 ∧
            (∀ᵐ x ∂volume.restrict D, f (x,t0) = b.toFun x-t0) ∧
            ∃ v : PParabolic.Space n → ℝ,
              v =ᵐ[volume.restrict D] b.toFun ∧ ContinuousOn v D := by
  classical
  obtain ⟨b,htrace,heq,M,hM,hbnd⟩ :=
    PParabolic.Elliptic.Internal.Resolutivity.Dirichlet.poisson_minimizer_for_datum hn p D hD hDb hDl g hg
  let U : Set (PParabolic.Space n × ℝ) := D ×ˢ (univ : Set ℝ)
  let u : PParabolic.Space n × ℝ → ℝ := fun z => b.toFun z.1-z.2
  have hU : IsOpen U := hD.prod isOpen_univ
  have hweak : PParabolic.IsWeakSolution p U u := by
    simpa [U,u] using
      (PParabolic.Elliptic.Internal.Resolutivity.Dirichlet.poisson_subtract_time_for_fixed_minimizer p D hD hDb hDl g b
        htrace heq M hM hbnd).2.2.2.2.1
  have hlocal : ∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ z ∂volume.restrict E, |u z| ≤ C := by
    intro E hE hEU
    obtain ⟨C,hC,hbound⟩ :=
      PParabolic.Dirichlet.Internal.Comparison.poisson_time_translate_local_bounds D b.toFun M hM hbnd E hE (by
        simpa [U] using hEU)
    exact ⟨C,hC,by simpa [u] using hbound⟩
  obtain ⟨⟨f,hfcont,hfae,_hunique⟩,_hfamily⟩ :=
    PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd37_full_range_continuous_representative.{0}
      (n := n) (by omega : 1 ≤ n) p U hU u hweak hlocal
  let I : Set ℝ := Ioo (-1 : ℝ) 1
  let UI : Set (PParabolic.Space n × ℝ) := D ×ˢ I
  have hUI : UI ⊆ U := by
    intro z hz
    exact ⟨hz.1, mem_univ z.2⟩
  have hUImeasure : volume.restrict UI =
      (volume.restrict D).prod (volume.restrict I) := by
    dsimp [UI]
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hfprod : f =ᵐ[(volume.restrict D).prod (volume.restrict I)]
      (fun z => b.toFun z.1-z.2) := by
    rw [← hUImeasure]
    exact (by simpa [U,u] using
      hfae.filter_mono (ae_mono (Measure.restrict_mono_set volume hUI)))
  have hswap : ∀ᵐ z : ℝ × PParabolic.Space n ∂
      ((volume.restrict I).prod (volume.restrict D)),
      f (z.2,z.1) = b.toFun z.2-z.1 := by
    exact (Measure.measurePreserving_swap
      (μ := volume.restrict I) (ν := volume.restrict D)).quasiMeasurePreserving.ae hfprod
  have hsections := Measure.ae_ae_of_ae_prod hswap
  have hsectionAndInterval : ∀ᵐ t ∂volume.restrict I,
      (∀ᵐ x ∂volume.restrict D, f (x,t) = b.toFun x-t) ∧ t ∈ I :=
    hsections.and (ae_restrict_mem (by dsimp [I]; exact measurableSet_Ioo))
  have hIpositive : 0 < volume I := by
    dsimp [I]
    exact isOpen_Ioo.measure_pos volume ⟨0, by norm_num⟩
  have hsectionNonempty : {t |
      (∀ᵐ x ∂volume.restrict D, f (x,t) = b.toFun x-t) ∧ t ∈ I}.Nonempty := by
    by_contra hnot
    have hfalse : ∀ᵐ t ∂volume.restrict I, False := by
      filter_upwards [hsectionAndInterval] with t ht
      exact hnot ⟨t,ht⟩
    have hzero' : volume I = 0 := by
      have hzero := (ae_iff.mp hfalse)
      simpa [Measure.restrict_apply MeasurableSet.univ] using hzero
    exact (ne_of_gt hIpositive) hzero'
  obtain ⟨t0,⟨ht0slice,ht0I⟩⟩ := hsectionNonempty
  let v : PParabolic.Space n → ℝ := fun x => f (x,t0)+t0
  have hsliceCont : ContinuousOn (fun x : PParabolic.Space n => f (x,t0)) D := by
    apply hfcont.comp (continuousOn_id.prodMk continuousOn_const)
    intro x hx
    exact ⟨hx,mem_univ t0⟩
  have hvcont : ContinuousOn v D := by
    dsimp [v]
    exact hsliceCont.add continuousOn_const
  have hvae : v =ᵐ[volume.restrict D] b.toFun := by
    filter_upwards [ht0slice] with x hx
    dsimp [v]
    rw [hx]
    ring
  refine ⟨b,htrace,heq,M,hM,hbnd,f,?_,?_,t0,ht0I,ht0slice,
    ⟨v,hvae,hvcont⟩⟩
  · simpa [U,u] using hfae
  · simpa [U] using hfcont

end Wiener.Resolutivity.Dirichlet
end
