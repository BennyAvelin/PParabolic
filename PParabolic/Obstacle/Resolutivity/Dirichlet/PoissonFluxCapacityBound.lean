/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Dirichlet.BoxUnion.UseUnionLipschitz
import PParabolic.Dirichlet.BoxUnion.UseSmoothCapDatum
import PParabolic.Supersolutions.Majorants
import PParabolic.Supersolutions.Classes
import PParabolic.Analysis.LipschitzBoundary
public import PParabolic.Elliptic.EllipticBoundaryCaps
import PParabolic.Equation.Weak.OpenDomain
import PParabolic.Elliptic.PoissonTimeData
import PParabolic.Equation.Weak.Basic.Restriction
import PParabolic.Obstacle.Resolutivity.Dirichlet.PoissonCapacityBound
import PParabolic.Dirichlet.BoxUnion.UseExteriorDensity
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set MeasureTheory Wiener
open scoped Topology ENNReal
namespace Wiener.Resolutivity.Dirichlet

private theorem db_dc23_exterior_geometry {n N : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (lo hi : Fin N → PParabolic.Space n)
    (hbox : ∀ j i, lo j i < hi j i)
    (hfaces : ∀ i, Function.Injective (fun q : Fin N × Bool =>
      if q.2 then hi q.1 i else lo q.1 i))
    (x0 : PParabolic.Space n) (hx0 : x0 ∈ frontier
      (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)))
    (r : ℝ) (hr : 0 < r) :
    let D : Set (PParabolic.Space n) := ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)
    IsOpen D ∧ Bornology.IsBounded D ∧ PParabolic.Analysis.HasLipschitzBoundary D ∧
    (∃ ν r0 : ℝ, 0 < ν ∧ 0 < r0 ∧ ∀ s : ℝ, 0 < s → s ≤ r0 →
      ENNReal.ofReal ν * volume (PParabolic.Elliptic.Internal.Comparison.centeredBall (0 : PParabolic.Space n) s) ≤
        volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 s \ D)) ∧
    ∃ g : PParabolic.Space n → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) g ∧
      (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧
      (∃ s : ℝ, 0 < s ∧
        ∀ x, PParabolic.spatialLength (x-x0) < s → g x = 0) ∧
      (∀ x, r ≤ PParabolic.spatialLength (x-x0) → g x = 1) ∧
      ∃ b : PParabolic.FunctionSpaces.W1pFunction D p.q, ∃ v : PParabolic.Space n → ℝ,
        PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D g b ∧
        (∀ φ : PParabolic.FunctionSpaces.W10pFunction D p.q,
          (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (b.grad x)))
            (PParabolic.HilbertVec.ofVec (φ.toW1pFunction.grad x))) =
          ∫ x in D, φ.toW1pFunction.toFun x) ∧
        v =ᵐ[volume.restrict D] b.toFun ∧
        ContinuousOn v (closure D) ∧
        (∀ x ∈ frontier D, v x = g x) ∧
        v x0 = 0 ∧
        g x0 = 0 ∧
        (∀ x ∈ closure D, 0 ≤ v x) ∧
        (∀ x ∈ D, 0 < v x) ∧
        (∀ x ∈ frontier D, r ≤ PParabolic.spatialLength (x-x0) → v x = 1) ∧
        (∀ x ∈ Set.diff (closure D) (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r), 0 < v x) ∧
        ((closure D \ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r).Nonempty →
          ∃ xMin ∈ closure D \ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r, ∃ β : ℝ,
            β = v xMin ∧ 0 < β ∧
              ∀ x ∈ closure D \ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r, β ≤ v x) := by
  classical
  dsimp only
  let D : Set (PParabolic.Space n) := ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)
  have hDopen : IsOpen D := isOpen_iUnion (fun j =>
    PParabolic.Equation.Internal.Comparison.spatialBox_isOpen (lo j) (hi j))
  have hboxcompact (j : Fin N) :
      IsCompact (closure (PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j))) :=
    PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact (lo j) (hi j)
  have hboxescompact : IsCompact
      (⋃ j, closure (PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j))) :=
    isCompact_iUnion hboxcompact
  have hDsubset : D ⊆ ⋃ j, closure (PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) := by
    intro x hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨j, subset_closure hj⟩
  have hDclosureSubset : closure D ⊆
      ⋃ j, closure (PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) :=
    closure_minimal hDsubset hboxescompact.isClosed
  have hDcompact : IsCompact (closure D) :=
    hboxescompact.of_isClosed_subset isClosed_closure hDclosureSubset
  have hDbounded : Bornology.IsBounded D :=
    hboxescompact.isBounded.subset hDsubset
  have hLipschitz : PParabolic.Analysis.HasLipschitzBoundary D :=
    PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.box_union_lipschitz hn lo hi hbox hfaces
  have hExteriorDensity :=
    PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.exterior_density_at_boundary hn D hDopen hLipschitz x0 hx0
  have hDC25 : ∀ (_hD : IsOpen D) (_hDb : Bornology.IsBounded D)
      (_hLip : PParabolic.Analysis.HasLipschitzBoundary D) (g : PParabolic.Space n → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) g →
      ∃ b : PParabolic.FunctionSpaces.W1pFunction D p.q, ∃ v : PParabolic.Space n → ℝ,
        PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D g b ∧
        (∀ φ : PParabolic.FunctionSpaces.W10pFunction D p.q,
          (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (b.grad x)))
            (PParabolic.HilbertVec.ofVec (φ.toW1pFunction.grad x))) =
          ∫ x in D, φ.toW1pFunction.toFun x) ∧
        v =ᵐ[volume.restrict D] b.toFun ∧
        ContinuousOn v (closure D) ∧
        (∀ x ∈ frontier D, v x = g x) ∧
        ((∀ x ∈ frontier D, 0 ≤ g x) →
          (∀ x ∈ closure D, 0 ≤ v x) ∧ ∀ x ∈ D, 0 < v x) := by
    intro hD hDb hLip g hg
    obtain ⟨b,v,htrace,hPDE,hAE,hcont,hboundary,hpositive⟩ :=
      PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.db_dc25_poisson_cap hn p D hD hDb hLip g hg
    refine ⟨b,v,htrace,?_,hAE,hcont,hboundary,hpositive⟩
    intro φ
    exact hPDE φ
  obtain ⟨g, hg, hg01, ⟨s, hs, hgnear⟩, hgone⟩ :=
    PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.smooth_cap_datum_at_point x0 r hr
  obtain ⟨b, v, htrace, heq, hvae, hcont, hboundary, hpositive⟩ :=
    hDC25 hDopen hDbounded hLipschitz g hg
  have hgfront : ∀ x ∈ frontier D, 0 ≤ g x :=
    fun x _ => (hg01 x).1
  have hvbounds := hpositive hgfront
  have hx0distance : PParabolic.spatialLength (x0-x0) < s := by
    rw [show PParabolic.spatialLength (x0-x0) = 0 by simp [PParabolic.Analysis.spatialLength_eq_norm]]
    exact hs
  have hgx0 : g x0 = 0 := hgnear x0 hx0distance
  have hvx0 : v x0 = 0 := by rw [hboundary x0 hx0, hgx0]
  let S : Set (PParabolic.Space n) := closure D \ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r
  have hScompact : IsCompact S :=
    hDcompact.of_isClosed_subset
      (isClosed_closure.sdiff (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 r)) sdiff_subset
  have hSpositive : ∀ x ∈ S, 0 < v x := by
    intro x hx
    by_cases hxD : x ∈ D
    · exact hvbounds.2 x hxD
    · have hxfront : x ∈ frontier D := by
        rw [hDopen.frontier_eq]
        exact ⟨hx.1, hxD⟩
      have hdist : r ≤ PParabolic.spatialLength (x-x0) := by
        apply le_of_not_gt
        intro hlt
        exact hx.2 (by simpa [PParabolic.Elliptic.Internal.Comparison.centeredBall] using hlt)
      rw [hboundary x hxfront, hgone x hdist]
      norm_num
  have hScont : ContinuousOn v S := hcont.mono (fun _ hx => hx.1)
  refine ⟨hDopen, hDbounded, hLipschitz, hExteriorDensity,
    ⟨g, hg, hg01, ⟨s, hs, hgnear⟩, hgone, ?_⟩⟩
  refine ⟨b, v, htrace, heq, hvae, hcont, hboundary, hvx0, hgx0,
    hvbounds.1, hvbounds.2, ?_, ?_, ?_⟩
  · intro x hx hdist
    rw [hboundary x hx, hgone x hdist]
  · intro x hx
    exact hSpositive x (show x ∈ S from hx)
  · intro hS
    obtain ⟨xMin, hxMin, hmin⟩ := hScompact.exists_isMinOn hS hScont
    exact ⟨xMin, hxMin, v xMin, rfl, hSpositive xMin hxMin,
      fun y hy => hmin hy⟩


private theorem pFlux_neg_scale {n : ℕ} (p : PParabolic.Exponent) (A : ℝ) (hA : 0 ≤ A)
    (G : PParabolic.HilbertVec n) :
    PParabolic.Equation.pFlux p (-(A • G)) = -(A^(p.val-1) • PParabolic.Equation.pFlux p G) := by
  by_cases hA0 : A = 0
  · subst A
    have hp : 0 < p.val-1 := by linarith [p.one_lt]
    simp [PParabolic.Equation.Internal.pFlux_zero, Real.zero_rpow hp.ne']
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    have hneg (V : PParabolic.HilbertVec n) : PParabolic.Equation.pFlux p (-V) = -PParabolic.Equation.pFlux p V := by
      simp only [PParabolic.Equation.pFlux, norm_neg, smul_neg]
    calc
      PParabolic.Equation.pFlux p (-(A • G)) = PParabolic.Equation.pFlux p (A • -G) := by congr 1; simp
      _ = A^(p.val-1) • PParabolic.Equation.pFlux p (-G) :=
        PParabolic.Equation.Internal.LocalEnergy.Scaling.pFlux_smul_pos p hApos (-G)
      _ = A^(p.val-1) • (-PParabolic.Equation.pFlux p G) := by rw [hneg]
      _ = -(A^(p.val-1) • PParabolic.Equation.pFlux p G) := by rw [smul_neg]

private theorem cap_time_kink_derivative (L t0 : ℝ) (hL : 0 ≤ L) :
    (∀ t, t ≠ t0 →
      deriv (fun s : ℝ => -L*|s-t0|) t = if t < t0 then L else -L) ∧
    (∀ᵐ t ∂(volume : Measure ℝ), deriv (fun s : ℝ => -L*|s-t0|) t ≤ L) := by
  have hder : ∀ t, t ≠ t0 →
      deriv (fun s : ℝ => -L*|s-t0|) t = if t < t0 then L else -L := by
    intro t ht
    by_cases hlt : t < t0
    · have he : (fun s : ℝ => -L*|s-t0|) =ᶠ[𝓝 t] (fun s => -L*(t0-s)) := by
        filter_upwards [Iio_mem_nhds hlt] with s hs
        rw [abs_of_nonpos (sub_nonpos.mpr hs.le)]
        ring
      have hlin : HasDerivAt (fun s : ℝ => -L*(t0-s)) L t := by
        simpa using ((hasDerivAt_const t t0).sub (hasDerivAt_id t)).const_mul (-L)
      simpa [hlt] using (hlin.congr_of_eventuallyEq he).deriv
    · have hgt : t0 < t := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm ht)
      have he : (fun s : ℝ => -L*|s-t0|) =ᶠ[𝓝 t] (fun s => -L*(s-t0)) := by
        filter_upwards [Ioi_mem_nhds hgt] with s hs
        rw [abs_of_nonneg (sub_nonneg.mpr hs.le)]
      have hlin : HasDerivAt (fun s : ℝ => -L*(s-t0)) (-L) t := by
        simpa using ((hasDerivAt_id t).sub_const t0).const_mul (-L)
      simpa [hlt] using (hlin.congr_of_eventuallyEq he).deriv
  refine ⟨hder, ?_⟩
  have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ t0 := by
    rw [ae_iff]
    simp only [not_not, Set.ofPred_eq_eq_singleton, measure_singleton]
  filter_upwards [hne] with t ht
  rw [hder t ht]
  split_ifs <;> linarith

private theorem pFlux_smul_nonneg_repair {n : ℕ} (p : PParabolic.Exponent) {A : ℝ}
    (hA : 0 ≤ A) (v : PParabolic.HilbertVec n) :
    PParabolic.Equation.pFlux p (A • v) = A^(p.val-1) • PParabolic.Equation.pFlux p v := by
  by_cases hA0 : A = 0
  · subst A
    have hp0 : 0 < p.val-1 := by linarith [p.one_lt]
    simp [PParabolic.Equation.Internal.pFlux_zero, Real.zero_rpow hp0.ne']
  · exact PParabolic.Equation.Internal.LocalEnergy.Scaling.pFlux_smul_pos p
      (lt_of_le_of_ne hA (Ne.symm hA0)) v

private theorem poisson_smooth_test_flux_equality_repair {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hl : PParabolic.Analysis.HasLipschitzBoundary D) (b : PParabolic.FunctionSpaces.W1pFunction D p.q)
    (heq : PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D ho hb hl b)
    (A : ℝ) (hA : 0 ≤ A) (ψ : PParabolic.Space n → ℝ)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ D) :
    (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (A • PParabolic.HilbertVec.ofVec (b.grad x)))
      (PParabolic.FunctionSpaces.smoothSpatialGradient ψ x)) = A^(p.val-1) * ∫ x in D, ψ x := by
  let η : ℝ → ℝ := fun _ => 1
  obtain ⟨T,hTv,hTg⟩ := PParabolic.Elliptic.Internal.Comparison.exists_w10p_compact_smooth_comp p ho hb b η
    (by fun_prop) 0 (by intro s; simp [η]) ψ hψ hcψ hsψ
  have hTgrad (x : PParabolic.Space n) :
      PParabolic.HilbertVec.ofVec (T.toW1pFunction.grad x) = PParabolic.FunctionSpaces.smoothSpatialGradient ψ x := by
    apply congrArg PParabolic.HilbertVec.ofVec
    funext i
    have hi := congrFun (congrFun hTg x) i
    simpa [η, PParabolic.FunctionSpaces.smoothSpatialGradient] using hi
  have hbase : (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (b.grad x)))
      (PParabolic.FunctionSpaces.smoothSpatialGradient ψ x)) = ∫ x in D, ψ x := by
    calc
      _ = ∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (b.grad x)))
          (PParabolic.HilbertVec.ofVec (T.toW1pFunction.grad x)) := by
            apply setIntegral_congr_ae
            · exact ho.measurableSet
            · filter_upwards [] with x _
              rw [hTgrad]
      _ = ∫ x in D, T.toW1pFunction.toFun x := heq T
      _ = ∫ x in D, ψ x := by
            apply setIntegral_congr_ae
            · exact ho.measurableSet
            · filter_upwards [] with x _
              simpa [η] using congrFun hTv x
  have hscale (x : PParabolic.Space n) :
      PParabolic.Equation.pFlux p (A • PParabolic.HilbertVec.ofVec (b.grad x)) =
        A^(p.val-1) • PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (b.grad x)) :=
    pFlux_smul_nonneg_repair p hA _
  calc
    _ = ∫ x in D, A^(p.val-1) * inner ℝ
        (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (b.grad x))) (PParabolic.FunctionSpaces.smoothSpatialGradient ψ x) := by
          apply setIntegral_congr_ae
          · exact ho.measurableSet
          · filter_upwards [] with x _
            rw [hscale, real_inner_smul_left]
    _ = A^(p.val-1) * ∫ x in D, inner ℝ
        (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (b.grad x))) (PParabolic.FunctionSpaces.smoothSpatialGradient ψ x) := by
          rw [integral_const_mul]
    _ = A^(p.val-1) * ∫ x in D, ψ x := by rw [hbase]

/-- The Poisson modification, retaining the exact cap representative, its
Poisson data, the scaled distributional identity, the time-kink pairing, and
the weak subsolution on the cylinder. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.db_dc23_poisson_cap {n N : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (lo hi : Fin N → PParabolic.Space n)
    (hbox : ∀ j i, lo j i < hi j i)
    (hfaces : ∀ i, Function.Injective (fun q : Fin N × Bool =>
      if q.2 then hi q.1 i else lo q.1 i))
    (x0 : PParabolic.Space n) (hx0 : x0 ∈ frontier
      (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)))
    (r : ℝ) (hr : 0 < r) :
    let D : Set (PParabolic.Space n) := ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)
    IsOpen D ∧ Bornology.IsBounded D ∧ PParabolic.Analysis.HasLipschitzBoundary D ∧
    (∃ ν r0 : ℝ, 0 < ν ∧ 0 < r0 ∧ ∀ s : ℝ, 0 < s → s ≤ r0 →
      ENNReal.ofReal ν * volume (PParabolic.Elliptic.Internal.Comparison.centeredBall (0 : PParabolic.Space n) s) ≤
        volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 s \ D)) ∧
    ∃ g : PParabolic.Space n → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) g ∧
      (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧
      (∃ s : ℝ, 0 < s ∧ ∀ x, PParabolic.spatialLength (x-x0) < s → g x = 0) ∧
      (∀ x, r ≤ PParabolic.spatialLength (x-x0) → g x = 1) ∧
      ∃ b : PParabolic.FunctionSpaces.W1pFunction D p.q, ∃ v : PParabolic.Space n → ℝ,
        PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D g b ∧
        (∀ φ : PParabolic.FunctionSpaces.W10pFunction D p.q,
          (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (b.grad x)))
            (PParabolic.HilbertVec.ofVec (φ.toW1pFunction.grad x))) =
          ∫ x in D, φ.toW1pFunction.toFun x) ∧
        v =ᵐ[volume.restrict D] b.toFun ∧
        ContinuousOn v (closure D) ∧
        (∀ x ∈ frontier D, v x = g x) ∧
        v x0 = 0 ∧ g x0 = 0 ∧
        (∀ x ∈ closure D, 0 ≤ v x) ∧
        (∀ x ∈ D, 0 < v x) ∧
        (∀ x ∈ frontier D, r ≤ PParabolic.spatialLength (x-x0) → v x = 1) ∧
        (∀ x ∈ Set.diff (closure D) (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r), 0 < v x) ∧
        ((closure D \ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r).Nonempty →
          ∃ xMin ∈ closure D \ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r, ∃ β : ℝ,
            β = v xMin ∧ 0 < β ∧
              ∀ x ∈ closure D \ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r, β ≤ v x) ∧
        let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n :=
          fun z => PParabolic.HilbertVec.ofVec (b.grad z.1)
        (∀ a d : ℝ, a < d →
          PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a d
            (fun z => b.toFun z.1) G) ∧
        (∀ A : ℝ, 0 ≤ A →
          (∀ x, PParabolic.Equation.pFlux p (-(A • PParabolic.HilbertVec.ofVec (b.grad x))) =
            -(A^(p.val-1) • PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (b.grad x)))) ∧
          (∀ φ : PParabolic.FunctionSpaces.W10pFunction D p.q,
            (∫ x in D,
              inner ℝ (PParabolic.Equation.pFlux p (-(A • PParabolic.HilbertVec.ofVec (b.grad x))))
                (PParabolic.HilbertVec.ofVec (φ.toW1pFunction.grad x))) =
            -(A^(p.val-1)) * ∫ x in D, φ.toW1pFunction.toFun x)) ∧
        (∀ L t0 : ℝ, 0 ≤ L →
          (∀ s t : ℝ,
            dist (-L * |s-t0|) (-L * |t-t0|) ≤ L * |s-t|) ∧
          (∀ᵐ t ∂(volume : Measure ℝ),
            deriv (fun s : ℝ => -L*|s-t0|) t ≤ L) ∧
          (∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
            Integrable (fun t => (-L) * (|t-t0| * deriv φ t)) volume ∧
            Integrable (fun t => (-L) * ((if t < t0 then (-1:ℝ) else 1) * φ t)) volume ∧
            -(∫ t, (-L) * (|t-t0| * deriv φ t)) =
              ∫ t, (-L) * ((if t < t0 then (-1:ℝ) else 1) * φ t))) ∧
        (∀ a d A : ℝ, a < d → 0 ≤ A →
          ∀ φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo a d),
          (∀ z, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) z) →
          (∫ z, inner ℝ
            (PParabolic.Equation.pFlux p (-(A • PParabolic.HilbertVec.ofVec (b.grad z.1))))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ : PParabolic.Space n × ℝ → ℝ) z)
            ∂(PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a d)) =
            -(A^(p.val-1)) *
              ∫ z, (φ : PParabolic.Space n × ℝ → ℝ) z
                ∂(PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a d)) ∧
        (∀ a d c t0 A L : ℝ, a < d → 0 ≤ A → 0 ≤ L →
          L ≤ A^(p.val-1) →
          PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a d)
            (fun z => c-A*v z.1-L*|z.2-t0|)) := by
  classical
  let D : Set (PParabolic.Space n) := ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)
  dsimp only
  have hgeometry := Wiener.Resolutivity.Dirichlet.db_dc23_exterior_geometry hn p lo hi hbox hfaces x0 hx0 r hr
  dsimp only at hgeometry
  rcases hgeometry with
    ⟨hopen,hbounded,hLip,hExteriorDensity,g,hg,hg01,hgnear,hgone,b,v,htrace,hpoisson,hvae,
      hcont,hboundary,hvx0,hgx0,hvnonneg,hvpos,hvfront,hvstrict,hmin⟩
  have hpoissonEq : PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D hopen hbounded hLip b := hpoisson
  let Gx : PParabolic.Space n → PParabolic.HilbertVec n := fun x => PParabolic.HilbertVec.ofVec (b.grad x)
  let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => Gx z.1
  have henergy (a d : ℝ) (had : a < d) :
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a d (fun z => b.toFun z.1) G := by
    have hsign := PParabolic.Elliptic.Internal.Comparison.poisson_absolute_time_kink_weak_signs p D
      hopen hbounded hLip b hpoissonEq a d 0 0 1 0 0 had
      (by norm_num) (by norm_num) (by norm_num)
    have hbarrier : PParabolic.Equation.Internal.Comparison.lateralTimeBarrier b.toFun 0 0 1 0 0 =
        (fun z : PParabolic.Space n × ℝ => b.toFun z.1) := by
      funext z
      simp [PParabolic.Equation.Internal.Comparison.lateralTimeBarrier]
    have henergySign := hsign.1
    rw [hbarrier] at henergySign
    simpa [G, Gx] using henergySign
  have hflux (A : ℝ) (hA : 0 ≤ A) (x : PParabolic.Space n) :
      PParabolic.Equation.pFlux p (-(A • Gx x)) = -(A^(p.val-1) • PParabolic.Equation.pFlux p (Gx x)) :=
    Wiener.Resolutivity.Dirichlet.pFlux_neg_scale p A hA (Gx x)
  have hpde (A : ℝ) (hA : 0 ≤ A) (φ : PParabolic.FunctionSpaces.W10pFunction D p.q) :
      (∫ x in D,
        inner ℝ (PParabolic.Equation.pFlux p (-(A • Gx x)))
          (PParabolic.HilbertVec.ofVec (φ.toW1pFunction.grad x))) =
        -(A^(p.val-1)) * ∫ x in D, φ.toW1pFunction.toFun x := by
    calc
      _ = ∫ x in D,
          -(A^(p.val-1)) * inner ℝ (PParabolic.Equation.pFlux p (Gx x))
            (PParabolic.HilbertVec.ofVec (φ.toW1pFunction.grad x)) := by
          apply setIntegral_congr_ae
          · exact hopen.measurableSet
          · filter_upwards [] with x hx
            rw [hflux A hA x]
            simp only [inner_neg_left, real_inner_smul_left]
            ring
      _ = -(A^(p.val-1)) *
          ∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (Gx x))
            (PParabolic.HilbertVec.ofVec (φ.toW1pFunction.grad x)) := by
          rw [integral_const_mul]
      _ = -(A^(p.val-1)) * ∫ x in D, φ.toW1pFunction.toFun x := by
          rw [hpoisson φ]
  have htime (L t0 : ℝ) (hL : 0 ≤ L) :
      (∀ s t : ℝ,
        dist (-L * |s-t0|) (-L * |t-t0|) ≤ L * |s-t|) ∧
      (∀ᵐ t ∂(volume : Measure ℝ),
        deriv (fun s : ℝ => -L*|s-t0|) t ≤ L) ∧
      (∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        Integrable (fun t => (-L) * (|t-t0| * deriv φ t)) volume ∧
        Integrable (fun t => (-L) * ((if t < t0 then (-1:ℝ) else 1) * φ t)) volume ∧
        -(∫ t, (-L) * (|t-t0| * deriv φ t)) =
          ∫ t, (-L) * ((if t < t0 then (-1:ℝ) else 1) * φ t)) := by
    refine ⟨?_, (Wiener.Resolutivity.Dirichlet.cap_time_kink_derivative L t0 hL).2, ?_⟩
    · intro s t
      rw [Real.dist_eq]
      have hdiff :
          (-L * |s-t0|)-(-L * |t-t0|) = -L * (|s-t0|-|t-t0|) := by ring
      rw [hdiff, abs_mul, abs_neg, abs_of_nonneg hL]
      have habs : abs (abs (s-t0)-abs (t-t0)) ≤ abs (s-t) := by
        calc
          _ ≤ abs ((s-t0)-(t-t0)) := abs_abs_sub_abs_le_abs_sub (s-t0) (t-t0)
          _ = |s-t| := by congr 1; ring
      exact mul_le_mul_of_nonneg_left habs hL
    · intro φ hφ hcφ
      obtain ⟨hi,hs,hidentity⟩ :=
        PParabolic.Equation.Internal.Comparison.absolute_time_kink_integration_by_parts t0 φ hφ hcφ
      refine ⟨hi.const_mul (-L), hs.const_mul (-L), ?_⟩
      calc
        -(∫ t, (-L) * (|t-t0| * deriv φ t)) =
            L * ∫ t, |t-t0| * deriv φ t := by
              rw [integral_const_mul]
              ring
        _ = L * (-(∫ t, (if t < t0 then (-1:ℝ) else 1) * φ t)) := by
              rw [hidentity]
        _ = ∫ t, (-L) * ((if t < t0 then (-1:ℝ) else 1) * φ t) := by
              rw [integral_const_mul]
              ring
  have hdistributional (a d A : ℝ) (had : a < d) (hA : 0 ≤ A)
      (φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo a d))
      (hφpos : ∀ z, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) z) :
      (∫ z, inner ℝ
        (PParabolic.Equation.pFlux p (-(A • Gx z.1)))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ : PParabolic.Space n × ℝ → ℝ) z)
        ∂(PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a d)) =
        -(A^(p.val-1)) *
          ∫ z, (φ : PParabolic.Space n × ℝ → ℝ) z
            ∂(PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a d) := by
    let Gplus : PParabolic.Space n → PParabolic.HilbertVec n := fun x => A • Gx x
    let Gminus : PParabolic.Space n → PParabolic.HilbertVec n := fun x => -(A • Gx x)
    let μ : Measure (PParabolic.Space n) := volume.restrict D
    let ν : Measure ℝ := volume.restrict (Ioo a d)
    have hGxMem : MemLp Gx p.q μ := by
      exact MemLp.of_eval_piLp b.gradMemLp
    have hGplusMem : MemLp Gplus p.q μ := by
      exact hGxMem.const_smul A
    have hGminusMem : MemLp Gminus p.q μ := by
      exact hGplusMem.neg
    have hspatialPlus (ψ : PParabolic.Space n → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
        (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ D) :
        (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (Gplus x))
          (PParabolic.FunctionSpaces.smoothSpatialGradient ψ x)) = A^(p.val-1) * ∫ x in D, ψ x := by
      simpa only [Gplus,Gx] using
        Wiener.Resolutivity.Dirichlet.poisson_smooth_test_flux_equality_repair p D hopen hbounded hLip b
          hpoissonEq A hA ψ hψ hcψ hsψ
    have hspatialMinus (ψ : PParabolic.Space n → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
        (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ D) :
        (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (Gminus x))
          (PParabolic.FunctionSpaces.smoothSpatialGradient ψ x)) = -(A^(p.val-1)) * ∫ x in D, ψ x := by
      have hbase : (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (Gx x))
          (PParabolic.FunctionSpaces.smoothSpatialGradient ψ x)) = ∫ x in D, ψ x := by
        simpa [Gx] using Wiener.Resolutivity.Dirichlet.poisson_smooth_test_flux_equality_repair p D hopen
          hbounded hLip b hpoissonEq (1 : ℝ) (by norm_num) ψ hψ hcψ hsψ
      calc
        _ = ∫ x in D, -(A^(p.val-1)) *
            inner ℝ (PParabolic.Equation.pFlux p (Gx x)) (PParabolic.FunctionSpaces.smoothSpatialGradient ψ x) := by
              apply setIntegral_congr_ae
              · exact hopen.measurableSet
              · filter_upwards [] with x _
                rw [show Gminus x = -(A • Gx x) by rfl, hflux A hA x]
                simp only [inner_neg_left, real_inner_smul_left]
                ring
        _ = -(A^(p.val-1)) *
            ∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (Gx x)) (PParabolic.FunctionSpaces.smoothSpatialGradient ψ x) := by
              rw [integral_const_mul]
        _ = -(A^(p.val-1)) * ∫ x in D, ψ x := by
              rw [hbase]
    have hs : tsupport (φ : PParabolic.Space n × ℝ → ℝ) ⊆ D ×ˢ Ioo a d := φ.property.2.2
    have hspatialSection (t : ℝ) :
        ContDiff ℝ (⊤ : ℕ∞) (fun x : PParabolic.Space n => (φ : PParabolic.Space n × ℝ → ℝ) (x,t)) := by
      exact φ.property.1.comp (contDiff_id.prodMk contDiff_const)
    have hcompactSection (t : ℝ) :
        HasCompactSupport (fun x : PParabolic.Space n => (φ : PParabolic.Space n × ℝ → ℝ) (x,t)) := by
      apply HasCompactSupport.intro (φ.property.2.1.image continuous_fst)
      intro x hx
      exact image_eq_zero_of_notMem_tsupport (fun hsupp => hx ⟨(x,t),hsupp,rfl⟩)
    have hsupportSection (t : ℝ) :
        tsupport (fun x : PParabolic.Space n => (φ : PParabolic.Space n × ℝ → ℝ) (x,t)) ⊆ D := by
      intro x hx
      exact (hs (tsupport_comp_subset_preimage (f := fun y : PParabolic.Space n => (y,t))
        (φ : PParabolic.Space n × ℝ → ℝ) (continuous_id.prodMk continuous_const) hx)).1
    have hsg (t : ℝ) (x : PParabolic.Space n) :
        PParabolic.FunctionSpaces.smoothSpatialGradient (fun y : PParabolic.Space n => (φ : PParabolic.Space n × ℝ → ℝ) (y,t)) x =
          PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ : PParabolic.Space n × ℝ → ℝ) (x,t) := by
      have hd : fderiv ℝ (fun y : PParabolic.Space n => (φ : PParabolic.Space n × ℝ → ℝ) (y,t)) x =
          (fderiv ℝ (φ : PParabolic.Space n × ℝ → ℝ) (x,t)).comp
            ((ContinuousLinearMap.id ℝ (PParabolic.Space n)).prod (0 : PParabolic.Space n →L[ℝ] ℝ)) :=
        ((φ.property.1.differentiable (by norm_num) (x,t)).hasFDerivAt.comp x
          ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x))).fderiv
      apply PiLp.ext
      intro i
      change fderiv ℝ (fun y => (φ : PParabolic.Space n × ℝ → ℝ) (y,t)) x (PParabolic.FunctionSpaces.Internal.basisVec i) = _
      rw [hd]
      rfl
    have hpoint (t : ℝ) :
        (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (Gminus x))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ : PParabolic.Space n × ℝ → ℝ) (x,t))) =
        -(A^(p.val-1)) * ∫ x in D, (φ : PParabolic.Space n × ℝ → ℝ) (x,t) := by
      have h := hspatialMinus (fun x => (φ : PParabolic.Space n × ℝ → ℝ) (x,t))
        (hspatialSection t) (hcompactSection t) (hsupportSection t)
      simpa only [← hsg t] using h
    let fMinus : PParabolic.Space n × ℝ → ℝ := fun z =>
      inner ℝ (PParabolic.Equation.pFlux p (Gminus z.1))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ : PParabolic.Space n × ℝ → ℝ) z)
    let fPlus : PParabolic.Space n × ℝ → ℝ := fun z =>
      inner ℝ (PParabolic.Equation.pFlux p (Gplus z.1))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ : PParabolic.Space n × ℝ → ℝ) z)
    have hfluxMinus : Integrable fMinus (μ.prod volume) := by
      have h := PParabolic.Elliptic.Internal.Comparison.stationary_flux_pairing_integrable p D hbounded Gminus
        hGminusMem a d (φ : PParabolic.Space n × ℝ → ℝ) φ.property.1 φ.property.2.1 hs
      simpa only [fMinus] using h
    have htest : Integrable (φ : PParabolic.Space n × ℝ → ℝ) (μ.prod volume) :=
      φ.property.1.continuous.integrable_of_hasCompactSupport φ.property.2.1
    have hboundMinus := PParabolic.Elliptic.Internal.Comparison.stationary_joint_flux_bound p D hbounded Gminus
      hGminusMem (-(A^(p.val-1))) a d
      (fun ψ hψ hcψ hsψ hψ0 => (hspatialMinus ψ hψ hcψ hsψ).le)
      (φ : PParabolic.Space n × ℝ → ℝ) φ.property.1 φ.property.2.1 hs hφpos
    have hboundPlus := PParabolic.Elliptic.Internal.Comparison.stationary_joint_flux_bound p D hbounded Gplus
      hGplusMem (A^(p.val-1)) a d
      (fun ψ hψ hcψ hsψ hψ0 => (hspatialPlus ψ hψ hcψ hsψ).le)
      (φ : PParabolic.Space n × ℝ → ℝ) φ.property.1 φ.property.2.1 hs hφpos
    have hodd (V : PParabolic.HilbertVec n) : PParabolic.Equation.pFlux p (-V) = -PParabolic.Equation.pFlux p V := by
      simp only [PParabolic.Equation.pFlux,norm_neg,smul_neg]
    have hpointNeg (z : PParabolic.Space n × ℝ) : fMinus z = -fPlus z := by
      simp only [fMinus,fPlus,Gminus,Gplus]
      rw [hodd, inner_neg_left]
    have hfull :
        (∫ z, fMinus z ∂(μ.prod volume)) =
          -(A^(p.val-1)) * ∫ z, (φ : PParabolic.Space n × ℝ → ℝ) z ∂(μ.prod volume) := by
      have hupper := integral_mono_ae hfluxMinus.integral_prod_right
        (htest.integral_prod_right.const_mul (-(A^(p.val-1))))
        (Filter.Eventually.of_forall (fun t => by
          simpa only [fMinus, μ] using (hpoint t).le))
      rw [← integral_prod_symm _ hfluxMinus, integral_const_mul,
        ← integral_prod_symm _ htest] at hupper
      have hlower0 := neg_le_neg hboundPlus
      have hlower : -(A^(p.val-1)) * ∫ z, (φ : PParabolic.Space n × ℝ → ℝ) z
          ∂(μ.prod volume) ≤ ∫ z, fMinus z ∂(μ.prod volume) := by
        calc
          _ = -(A^(p.val-1) * ∫ z, (φ : PParabolic.Space n × ℝ → ℝ) z ∂(μ.prod volume)) := by ring
          _ ≤ -(∫ z, fPlus z ∂(μ.prod volume)) := by
                simpa only [fPlus] using hlower0
          _ = ∫ z, fMinus z ∂(μ.prod volume) := by
                rw [← integral_neg]
                apply integral_congr_ae
                exact Filter.Eventually.of_forall (fun z => (hpointNeg z).symm)
      have hEq := le_antisymm hupper hlower
      simpa only [fMinus] using hEq
    have hzero (z : PParabolic.Space n × ℝ)
        (hz : z ∉ (Set.univ : Set (PParabolic.Space n)) ×ˢ Ioo a d) : fMinus z = 0 := by
      have hnotTime : z.2 ∉ Ioo a d := by
        intro ht
        exact hz ⟨Set.mem_univ _,ht⟩
      have hnotSupport : z ∉ tsupport (φ : PParabolic.Space n × ℝ → ℝ) := by
        intro hsupp
        exact hnotTime ((hs hsupp).2)
      have hd := fderiv_of_notMem_tsupport ℝ hnotSupport
      have hgrad :
          PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ : PParabolic.Space n × ℝ → ℝ) z = 0 := by
        apply PiLp.ext
        intro i
        simp [PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient,hd]
      simp [fMinus,hgrad]
    have hzeroTest (z : PParabolic.Space n × ℝ)
        (hz : z ∉ (Set.univ : Set (PParabolic.Space n)) ×ˢ Ioo a d) :
        (φ : PParabolic.Space n × ℝ → ℝ) z = 0 := by
      have hnotTime : z.2 ∉ Ioo a d := by
        intro ht
        exact hz ⟨Set.mem_univ _,ht⟩
      have hnotSupport : z ∉ tsupport (φ : PParabolic.Space n × ℝ → ℝ) := by
        intro hsupp
        exact hnotTime ((hs hsupp).2)
      exact image_eq_zero_of_notMem_tsupport hnotSupport
    have hmeasure : (μ.prod volume).restrict
        ((Set.univ : Set (PParabolic.Space n)) ×ˢ Ioo a d) =
          PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a d := by
      dsimp [μ, PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure]
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    have hconvert (f : PParabolic.Space n × ℝ → ℝ)
        (hzero' : ∀ z, z ∉ (Set.univ : Set (PParabolic.Space n)) ×ˢ Ioo a d → f z = 0) :
        (∫ z, f z ∂(μ.prod volume)) =
          ∫ z, f z ∂(PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a d) := by
      calc
        _ = ∫ z in (Set.univ : Set (PParabolic.Space n)) ×ˢ Ioo a d, f z ∂(μ.prod volume) :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero hzero').symm
        _ = ∫ z, f z ∂((μ.prod volume).restrict
            ((Set.univ : Set (PParabolic.Space n)) ×ˢ Ioo a d)) := rfl
        _ = _ := by rw [hmeasure]
    have hfull' := hfull
    rw [hconvert fMinus hzero] at hfull'
    rw [hconvert (φ : PParabolic.Space n × ℝ → ℝ) hzeroTest] at hfull'
    exact hfull'

  have hweak (a d c t0 A L : ℝ) (had : a < d) (hA : 0 ≤ A)
      (hL : 0 ≤ L) (hAL : L ≤ A^(p.val-1)) :
      PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a d)
        (fun z => c-A*v z.1-L*|z.2-t0|) := by
    let U : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo a d
    let μ : Measure (PParabolic.Space n) := volume.restrict D
    let ν : Measure ℝ := volume.restrict (Ioo a d)
    let uBase : PParabolic.Space n × ℝ → ℝ :=
      fun z => -(PParabolic.Equation.Internal.Comparison.lateralTimeBarrier b.toFun (-c) 0 A L t0 z)
    let uRep : PParabolic.Space n × ℝ → ℝ := fun z => c-A*v z.1-L*|z.2-t0|
    have hrepProduct :
        (fun z : PParabolic.Space n × ℝ => v z.1) =ᵐ[μ.prod ν]
          (fun z => b.toFun z.1) := by
      have h := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae hvae
      filter_upwards [h] with z hz
      exact hz
    have hvalueProduct : uBase =ᵐ[μ.prod ν] uRep := by
      filter_upwards [hrepProduct] with z hz
      dsimp [uBase,uRep,PParabolic.Equation.Internal.Comparison.lateralTimeBarrier]
      rw [hz]
      ring
    have hmeasure : volume.restrict U = PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a d := by
      change volume.restrict (D ×ˢ Ioo a d) = _
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
        PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure]
    have hvalueU : uBase =ᵐ[volume.restrict U] uRep := by
      rw [hmeasure]
      exact hvalueProduct
    have hsign := PParabolic.Elliptic.Internal.Comparison.poisson_absolute_time_kink_weak_signs p D
      hopen hbounded hLip b hpoissonEq a d (-c) 0 A L t0 had hA hL hAL
    have hsource : PParabolic.IsWeakSubsolution p U uBase := by
      simpa [uBase, PParabolic.Equation.Internal.Comparison.lateralTimeBarrier] using hsign.2.2.2
    rcases hsource with ⟨hlocalBase,Gbase,hcoherentBase,hineqBase⟩
    have hlocalRep : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p U uRep := by
      refine ⟨hlocalBase.1.congr hvalueU, ?_⟩
      intro E hE s t hst hcompact hclosure
      obtain ⟨z,hz,hsection⟩ := hlocalBase.2 E hE s t hst hcompact hclosure
      have hsub : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E s t ≤
          PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a d := by
        have htimeMid : (s+t)/2 ∈ Ioo s t := by
          exact ⟨by linarith, by linarith⟩
        have hDsub : E ⊆ D := by
          intro x hx
          have hmem : (x,(s+t)/2) ∈
              PParabolic.spaceTimeCylinder E s t := ⟨hx,htimeMid⟩
          have hUmem := hclosure (subset_closure hmem)
          exact hUmem.1
        by_cases hEnonempty : E.Nonempty
        · obtain ⟨x,hx⟩ := hEnonempty
          have htimesub : Ioo s t ⊆ Ioo a d := by
            intro τ hτ
            have hmem : (x,τ) ∈ PParabolic.spaceTimeCylinder E s t := ⟨hx,hτ⟩
            exact (hclosure (subset_closure hmem)).2
          exact PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono hDsub htimesub
        · have hEempty : E = ∅ := Set.not_nonempty_iff_eq_empty.mp hEnonempty
          calc
            PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E s t = 0 := by
              simp [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,hEempty]
            _ ≤ PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a d := Measure.zero_le _
      have hvalueSlab := ae_mono hsub hvalueProduct
      have hsections := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hvalueSlab
      refine ⟨z,hz,?_⟩
      filter_upwards [hsection,hsections] with τ hτ hτeq
      exact hτ.trans hτeq
    have hcoherentRep : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U uRep Gbase := by
      refine ⟨hcoherentBase.1,?_⟩
      intro E hE s t hst hcompact hclosure
      have hsub : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E s t ≤
          PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a d := by
        have htimeMid : (s+t)/2 ∈ Ioo s t := by
          exact ⟨by linarith, by linarith⟩
        have hDsub : E ⊆ D := by
          intro x hx
          have hmem : (x,(s+t)/2) ∈
              PParabolic.spaceTimeCylinder E s t := ⟨hx,htimeMid⟩
          exact (hclosure (subset_closure hmem)).1
        by_cases hEnonempty : E.Nonempty
        · obtain ⟨x,hx⟩ := hEnonempty
          have htimesub : Ioo s t ⊆ Ioo a d := by
            intro τ hτ
            have hmem : (x,τ) ∈ PParabolic.spaceTimeCylinder E s t := ⟨hx,hτ⟩
            exact (hclosure (subset_closure hmem)).2
          exact PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono hDsub htimesub
        · have hEempty : E = ∅ := Set.not_nonempty_iff_eq_empty.mp hEnonempty
          calc
            PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E s t = 0 := by
              simp [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,hEempty]
            _ ≤ PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a d := Measure.zero_le _
      exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := (hcoherentBase.2 E hE s t hst hcompact hclosure))
        (ae_mono hsub hvalueProduct) (by filter_upwards [] with z; rfl))
    refine ⟨hlocalRep,Gbase,hcoherentRep,?_⟩
    intro φ hφ
    have hintegrand :
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p uRep Gbase (φ : PParabolic.Space n × ℝ → ℝ) =ᵐ[
          volume.restrict U]
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p uBase Gbase (φ : PParabolic.Space n × ℝ → ℝ) := by
      filter_upwards [hvalueU] with z hz
      simp [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,hz]
    calc
      (∫ z in U,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p uRep Gbase (φ : PParabolic.Space n × ℝ → ℝ) z) =
        ∫ z in U,
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p uBase Gbase (φ : PParabolic.Space n × ℝ → ℝ) z :=
            integral_congr_ae hintegrand
      _ ≤ 0 := hineqBase φ hφ
  refine ⟨hopen,hbounded,hLip,hExteriorDensity,g,hg,hg01,hgnear,hgone,b,v,htrace,hpoissonEq,
    hvae,hcont,hboundary,hvx0,hgx0,hvnonneg,hvpos,hvfront,hvstrict,hmin,?_,?_,?_,?_,?_⟩
  · intro a d had
    exact henergy a d had
  · intro A hA
    exact ⟨fun x => hflux A hA x, hpde A hA⟩
  · exact htime
  · intro a d A had hA φ hφpos
    exact hdistributional a d A had hA φ hφpos
  · intro a d c t0 A L had hA hL hAL
    exact hweak a d c t0 A L had hA hL hAL


end Wiener.Resolutivity.Dirichlet
