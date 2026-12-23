/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Resolutivity.Data.Lipschitz
public import PParabolic.Equation.Resolutivity.Data.Euler
import PParabolic.Analysis.LpSections
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Data
end Wiener.Resolutivity.Data

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology

namespace Wiener.Resolutivity.Data

/-- In dimension at least one, jointly continuous data with common compact spatial support, spatial
and temporal Lipschitz bounds, and matching Sobolev slices of uniformly bounded gradient energy
have a uniform squared L² resolvent error bound in terms of the supremum of those gradient
energies. -/
theorem _root_.PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent_uniform_L2_energy
    {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) {T Lx Lt : ℝ}
    (hT : 0 < T)
    (G : PParabolic.Space n × Icc (0 : ℝ) T → ℝ) (hG : Continuous G)
    (hSupport : ∃ K : Set (PParabolic.Space n), IsCompact K ∧
      ∀ t x, x ∉ K → G (x, t) = 0)
    (z : ∀ _t : Icc (0 : ℝ) T,
      PParabolic.Sobolev p
        (isOpen_univ : IsOpen (Set.univ : Set (PParabolic.Space n))))
    (hvalue : ∀ t, (z t).val.fst =ᵐ[volume] fun x => G (x, t))
    (hsp : ∀ t x y, |G (x, t) - G (y, t)| ≤
      Lx * PParabolic.spatialLength (x - y))
    (htime : ∀ x s t, |G (x, t) - G (x, s)| ≤
      Lt * |(t : ℝ) - (s : ℝ)|)
    (B : ℝ)
    (hB : B = sSup (Set.range fun t : Icc (0 : ℝ) T =>
      ∫ x, ‖(z t).val.snd x‖ ^ p.val ∂(volume : Measure (PParabolic.Space n))))
    (hBdd : BddAbove (Set.range fun t : Icc (0 : ℝ) T =>
      ∫ x, ‖(z t).val.snd x‖ ^ p.val ∂(volume : Measure (PParabolic.Space n)))) :
    let data : Icc (0 : ℝ) T → Lp ℝ 2 (volume : Measure (PParabolic.Space n)) :=
      fun t => PParabolic.Equation.Internal.Resolutivity.Data.sourceSliceLp G hG hSupport t
    let sourceSup : ℝ :=
      sSup (Set.range fun q : PParabolic.Space n × Icc (0 : ℝ) T => |G q|)
    ∀ lam : ℝ, (hlam : 0 < lam) →
      let resolventValue : Icc (0 : ℝ) T → PParabolic.Space n → ℝ := fun t x =>
        (PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam (data t)).val.fst x
      ∃ F : PParabolic.Space n × Icc (0 : ℝ) T → ℝ,
        Continuous F ∧
        (∀ t, (fun x => F (x, t)) =ᵐ[volume] fun x => resolventValue t x) ∧
        (∀ H : PParabolic.Space n × Icc (0 : ℝ) T → ℝ, Continuous H →
          (∀ t, (fun x => H (x, t)) =ᵐ[volume] fun x => resolventValue t x) →
          H = F) ∧
        (∀ x y t s,
          |F (x, t) - F (y, s)| ≤
            Lx * PParabolic.spatialLength (x - y) + Lt * |(t : ℝ) - (s : ℝ)|) ∧
        (∀ x t, |F (x, t)| ≤ sourceSup) ∧
        sSup (Set.range fun q : PParabolic.Space n × Icc (0 : ℝ) T => |F q|) ≤ sourceSup ∧
        let difference : Icc (0 : ℝ) T → Lp ℝ 2 (volume : Measure (PParabolic.Space n)) :=
          fun t => (PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam (data t)).val.fst - data t
        (∀ t, (difference t : PParabolic.Space n → ℝ) =ᵐ[volume]
          fun x => F (x, t) - G (x, t)) ∧
        sSup (Set.range fun t => ‖difference t‖ ^ (2 : ℕ)) ≤ 2 * lam * B / p.val := by
  classical
  let data : Icc (0 : ℝ) T → Lp ℝ 2 (volume : Measure (PParabolic.Space n)) :=
    fun t => PParabolic.Equation.Internal.Resolutivity.Data.sourceSliceLp G hG hSupport t
  let sourceSup : ℝ :=
    sSup (Set.range fun q : PParabolic.Space n × Icc (0 : ℝ) T => |G q|)
  intro data sourceSup lam hlam resolventValue
  let difference : Icc (0 : ℝ) T → Lp ℝ 2 (volume : Measure (PParabolic.Space n)) :=
    fun t => (PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam (data t)).val.fst - data t
  have hW1p : ∀ t : Icc (0 : ℝ) T,
      ∃ w : PParabolic.Sobolev p
        (isOpen_univ : IsOpen (Set.univ : Set (PParabolic.Space n))),
        (w.val.fst : PParabolic.Space n → ℝ) =ᵐ[volume] fun x => G (x, t) := by
    intro t
    exact ⟨z t, hvalue t⟩
  obtain ⟨F, hFcontinuous, hFslice, hFunique, hFjoint, hFpoint, hFrange⟩ :=
    PParabolic.Equation.Internal.Resolutivity.Data.exists_unique_jointly_continuous_resolvent_source hn p hT G hG hSupport
      hW1p hsp htime lam hlam
  have hDifferenceRep (t : Icc (0 : ℝ) T) :
      (difference t : PParabolic.Space n → ℝ) =ᵐ[volume]
        fun x => F (x, t) - G (x, t) := by
    filter_upwards [Lp.coeFn_sub
        (PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam (data t)).val.fst (data t),
      hFslice t, PParabolic.Equation.Internal.Resolutivity.Data.sourceSliceLp_ae G hG hSupport t] with x hsub hF hGx
    have hF' : F (x, t) =
        (PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam (data t)).val.fst x := by
      simpa [data] using hF
    calc
      ((difference t : Lp ℝ 2 (volume : Measure (PParabolic.Space n))) x) =
          (PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam (data t)).val.fst x - data t x := by
        simpa only [Pi.sub_apply] using hsub
      _ = F (x, t) - G (x, t) := by rw [hF'.symm, hGx]
  have hEnergyBound (t : Icc (0 : ℝ) T) :
      ‖difference t‖ ^ (2 : ℕ) ≤ 2 * lam * B / p.val := by
    let zt := z t
    have hdataAE : (data t : PParabolic.Space n → ℝ) =ᵐ[volume]
        fun x => G (x, t) := PParabolic.Equation.Internal.Resolutivity.Data.sourceSliceLp_ae G hG hSupport t
    have hztdata : (zt.val.fst : PParabolic.Space n → ℝ) =ᵐ[volume]
        (data t : PParabolic.Space n → ℝ) := (hvalue t).trans hdataAE.symm
    have hgradientMem : MemLp (fun x : PParabolic.Space n => zt.val.snd x)
        p.q (volume : Measure (PParabolic.Space n)) := by
      simpa only [Measure.restrict_univ] using (Lp.memLp zt.val.snd)
    let gradient : Lp (PParabolic.HilbertVec n) p.q
        (volume : Measure (PParabolic.Space n)) :=
      hgradientMem.toLp (fun x => zt.val.snd x)
    have hgradientAE : (gradient : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume]
        fun x => zt.val.snd x := hgradientMem.coeFn_toLp
    have hgradientRest : (fun x : PParabolic.Space n => zt.val.snd x) =ᵐ[
        volume.restrict (Set.univ : Set (PParabolic.Space n))]
        fun x => gradient x := by
      simpa only [Measure.restrict_univ] using hgradientAE.symm
    have hvalueRest : (zt.val.fst : PParabolic.Space n → ℝ) =ᵐ[
        volume.restrict (Set.univ : Set (PParabolic.Space n))]
        (data t : PParabolic.Space n → ℝ) := by
      simpa only [Measure.restrict_univ] using hztdata
    let pair : WithLp 1
        (Lp ℝ 2 (volume : Measure (PParabolic.Space n)) ×
          Lp (PParabolic.HilbertVec n) p.q (volume : Measure (PParabolic.Space n))) :=
      WithLp.toLp 1 (data t, gradient)
    have hpairWeak : PParabolic.FunctionSpaces.HasWeakGradientOn Set.univ
        (pair.fst : PParabolic.Space n → ℝ)
        (fun x i => pair.snd x i) := by
      have hzweak : PParabolic.FunctionSpaces.HasWeakGradientOn Set.univ
          (zt.val.fst : PParabolic.Space n → ℝ)
          (fun x i => zt.val.snd x i) := zt.property
      have hcoordinate : ∀ i : Fin n,
          (fun x => zt.val.snd x i) =ᵐ[
            volume.restrict (Set.univ : Set (PParabolic.Space n))]
            fun x => pair.snd x i := by
        intro i
        filter_upwards [hgradientRest] with x hx
        exact congrArg (fun v : PParabolic.HilbertVec n => v i) hx
      have hzdata := (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := hzweak) hvalueRest hcoordinate)
      simpa [pair] using hzdata
    let competitor : PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule
        (n := n) p :=
      ⟨pair, (PParabolic.FunctionSpaces.Resolutivity.mem_wholeSpaceHomogeneousGraphSubmodule_iff
        (n := n) p pair).2 hpairWeak⟩
    have hmin : ∀ w : PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule
        (n := n) p,
        PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceResolventFunctional p lam (data t)
            (PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam (data t)) ≤
          PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceResolventFunctional p lam (data t) w := by
      change ∀ w, PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceResolventFunctional p lam (data t)
          (Classical.choose (ExistsUnique.exists
            (PParabolic.FunctionSpaces.Internal.Resolutivity.Data.exists_unique_wholeSpaceResolvent_minimizer p hn lam hlam (data t)))) ≤
          PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceResolventFunctional p lam (data t) w
      exact Classical.choose_spec (ExistsUnique.exists
        (PParabolic.FunctionSpaces.Internal.Resolutivity.Data.exists_unique_wholeSpaceResolvent_minimizer p hn lam hlam (data t)))
    have hcompare := hmin competitor
    have hcompareRaw :
        (1 / 2 : ℝ) * ‖(PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam (data t)).val.fst - data t‖ ^ 2 +
          lam / p.val * ‖(PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam (data t)).val.snd‖ ^ p.val ≤
        lam / p.val * ‖gradient‖ ^ p.val := by
      simpa [PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceResolventFunctional, competitor, pair] using hcompare
    have hgradientNormEq : ‖gradient‖ ^ p.val = ‖zt.val.snd‖ ^ p.val := by
      rw [PParabolic.Analysis.Internal.lp_norm_rpow_integral p gradient,
        PParabolic.Analysis.Internal.lp_norm_rpow_integral p zt.val.snd]
      have hIntegrand : (fun x : PParabolic.Space n => ‖gradient x‖ ^ p.val) =ᵐ[volume]
          fun x => ‖zt.val.snd x‖ ^ p.val := by
        filter_upwards [hgradientAE] with x hx
        rw [hx]
      simpa only [Measure.restrict_univ] using (integral_congr_ae hIntegrand)
    have hcompare' :
        (1 / 2 : ℝ) * ‖(PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam (data t)).val.fst - data t‖ ^ 2 +
          lam / p.val * ‖(PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam (data t)).val.snd‖ ^ p.val ≤
        lam / p.val * ‖zt.val.snd‖ ^ p.val := by
      rw [hgradientNormEq] at hcompareRaw
      exact hcompareRaw
    have hresolventGradientNonneg :
        0 ≤ lam / p.val * ‖(PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam (data t)).val.snd‖ ^ p.val := by
      exact mul_nonneg (div_nonneg hlam.le p.pos.le)
        (Real.rpow_nonneg (norm_nonneg _) _)
    have hdifferenceBound :
        ‖difference t‖ ^ 2 ≤ 2 * (lam / p.val) * ‖zt.val.snd‖ ^ p.val := by
      dsimp [difference]
      nlinarith [hcompare', hresolventGradientNonneg]
    have hgradientIntegral :
        ∫ x, ‖zt.val.snd x‖ ^ p.val ∂(volume : Measure (PParabolic.Space n)) ≤ B := by
      rw [hB]
      exact le_csSup hBdd ⟨t, rfl⟩
    have hgradientNorm : ‖zt.val.snd‖ ^ p.val ≤ B := by
      rw [PParabolic.Analysis.Internal.lp_norm_rpow_integral p zt.val.snd]
      simpa only [setIntegral_univ] using hgradientIntegral
    have hcoefficient : 0 ≤ 2 * (lam / p.val) :=
      mul_nonneg (by norm_num) (div_nonneg hlam.le p.pos.le)
    calc
      ‖difference t‖ ^ (2 : ℕ) ≤ 2 * (lam / p.val) * ‖zt.val.snd‖ ^ p.val :=
        hdifferenceBound
      _ ≤ 2 * (lam / p.val) * B :=
        mul_le_mul_of_nonneg_left hgradientNorm hcoefficient
      _ = 2 * lam * B / p.val := by ring
  have hRangeNonempty :
      (Set.range fun t : Icc (0 : ℝ) T => ‖difference t‖ ^ (2 : ℕ)).Nonempty := by
    let tzero : Icc (0 : ℝ) T := ⟨0, ⟨le_rfl, hT.le⟩⟩
    exact ⟨‖difference tzero‖ ^ (2 : ℕ), ⟨tzero, rfl⟩⟩
  have hUniform :
      sSup (Set.range fun t : Icc (0 : ℝ) T => ‖difference t‖ ^ (2 : ℕ)) ≤
        2 * lam * B / p.val := by
    apply csSup_le hRangeNonempty
    rintro q ⟨t, rfl⟩
    exact hEnergyBound t
  exact ⟨F, hFcontinuous, hFslice, hFunique, hFjoint, hFpoint, hFrange,
    hDifferenceRep, hUniform⟩

end Wiener.Resolutivity.Data

end
