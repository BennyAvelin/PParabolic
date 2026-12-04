/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
import PParabolic.Analysis.Euclidean
import PParabolic.Analysis.Exponent
public import PParabolic.Supersolutions.Explicit.BottomPowerBarriers
import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import PParabolic.Existence.HomogeneousReplacement.Degenerate.SmoothLiftingStep
public import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Resolutivity.Dirichlet.OrderedLiftComparison.EnergySolution
import PParabolic.Dirichlet.BoxUnion.BottomPowerFluxBarrier
import PParabolic.Dirichlet.BoxUnion.BarrierSandwich.Bottom
import PParabolic.Obstacle.Resolutivity.Dirichlet.BarrierSandwich.NeighborhoodGraphEnergy
import PParabolic.Obstacle.Resolutivity.Dirichlet.BoundaryApproximation.LateralLimit
import PParabolic.Dirichlet.BoxUnion.BoundaryApproximation
import PParabolic.Equation.Weak.OpenDomain
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Topology.Bornology.Basic
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Filter

@[expose] public section
noncomputable section

open Wiener MeasureTheory Set Filter
open Wiener.Evolution Wiener.Replacement
open Wiener.LocalEnergy.Weak
open scoped ENNReal Topology

namespace Wiener.Resolutivity.Dirichlet

private abbrev dd42BottomLimitResult
    {n : ℕ} (_hn : 1 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a H : ℝ} (hH : 0 < H) (f : PParabolic.Space n × ℝ → ℝ)
    (_hf : ContinuousOn f
      ((closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a (a+H))))
    (F : ℕ → PParabolic.Existence.Replacement.SmoothLifting D a (a+H))
    (S : ∀ j, PParabolic.BoxUnionEnergySolution p hD hDb hH (F j))
    (_u v : ℕ → PParabolic.Space n × ℝ → ℝ)
    (x₀ : PParabolic.Space n) (_hx₀ : x₀ ∈ closure D) (ε : ℝ) (_hε : 0 < ε) : Prop :=
    let P : Set (PParabolic.Space n × ℝ) :=
      (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a (a+H))
    let rho : PParabolic.Space n × ℝ → ℝ := fun y =>
      Real.sqrt (PParabolic.spatialLength (y.1-x₀)^2 + (y.2-a)^2)
    let Q : PParabolic.Space n × ℝ → ℝ := fun y =>
      PParabolic.spatialLength (y.1-x₀)^(p.val/(p.val-1)) + (y.2-a)
    (∃ M r J₀ m K L yₘ B,
      0 < M ∧
      (∀ j, ∀ z ∈ P, |(F j).toFun z| ≤ M) ∧
      (∀ j, ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+H), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        |(S j).path t x + (F j).toFun (x,t.val)| ≤ M) ∧
      0 < r ∧ IsCompact {y | y ∈ P ∧ r ≤ rho y} ∧
      0 < m ∧ yₘ ∈ P ∧ r ≤ rho yₘ ∧ Q yₘ = m ∧
      (∀ y ∈ P, r ≤ rho y → m ≤ Q y) ∧
      (2*M + |f (x₀,a)| + 1) / m ≤ K ∧
      0 < K ∧
      K ≤ L ∧
      (n : ℝ) * (K*(p.val/(p.val-1)))^(p.val-1) ≤ L ∧
      B = PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x₀ a K L ∧
      PParabolic.IsWeakSupersolution p univ B ∧
      B (x₀,a) = 0 ∧
      (∀ z ∈ D ×ˢ Ioo a (a+H), 0 ≤ B z) ∧
      ∀ j, J₀ ≤ j → ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H),
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
          f (x₀,a) - ε/3 - B (x,t.val) ≤
            (S j).path.interior t x + (F j).toFun (x,t.val) ∧
          (S j).path.interior t x + (F j).toFun (x,t.val) ≤
              f (x₀,a) + ε/3 + B (x,t.val)) ∧
    ∃ J : ℕ, ∃ (N : Set (PParabolic.Space n × ℝ)),
      IsOpen N ∧ (x₀,a) ∈ N ∧
      ∀ j (_hj : J ≤ j) z,
        z ∈ N ∩ (D ×ˢ Ioo a (a+H)) → |v j z - f (x₀,a)| ≤ ε

private theorem dd42_ae_le_of_sections
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    (f g : α × β → ℝ) (hf : AEStronglyMeasurable f (μ.prod ν))
    (hg : AEStronglyMeasurable g (μ.prod ν))
    (hsec : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, f (x,t) ≤ g (x,t)) :
    ∀ᵐ y ∂μ.prod ν, f y ≤ g y := by
  let F := hf.mk f
  let G := hg.mk g
  have hfF : f =ᵐ[μ.prod ν] F := hf.ae_eq_mk
  have hgG : g =ᵐ[μ.prod ν] G := hg.ae_eq_mk
  have hFs : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, f (x,t) = F (x,t) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hfF
  have hGs : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, g (x,t) = G (x,t) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hgG
  have hm : MeasurableSet {y : α × β | F y ≤ G y} :=
    measurableSet_le hf.stronglyMeasurable_mk.measurable
      hg.stronglyMeasurable_mk.measurable
  have hFGs : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, F (x,t) ≤ G (x,t) := by
    filter_upwards [hsec,hFs,hGs] with t ht hft hgt
    filter_upwards [ht,hft,hgt] with x hx hfx hgx
    rw [← hfx,← hgx]
    exact hx
  have hFG : ∀ᵐ y ∂μ.prod ν, F y ≤ G y :=
    (Measure.ae_prod_iff_ae_ae hm).2 ((Measure.ae_ae_comm hm).2 hFGs)
  filter_upwards [hFG,hfF,hgG] with y hy hfy hgy
  rw [← hfy, ← hgy] at hy
  exact hy

/-- The radial bottom barrier gives a late-index neighborhood bound for the continuous representatives associated with the lateral boundary limit. -/
private theorem dd42_bottom_limit_for_family
    {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a H : ℝ} (hH : 0 < H)
    (f : PParabolic.Space n × ℝ → ℝ)
    (hf : ContinuousOn f
      ((closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a (a+H))))
    (F : ℕ → PParabolic.Existence.Replacement.SmoothLifting D a (a+H))
    (hconv : ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
      ∀ z ∈ (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a (a+H)),
        |(F j).toFun z - f z| < ε)
    (S : ∀ j, PParabolic.BoxUnionEnergySolution p hD hDb hH (F j))
    (u v : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hPublicRep : ∀ j,
      PParabolic.IsWeakSolution p (D ×ˢ Ioo a (a+H)) (u j) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H),
        (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => (S j).path.interior t x + (F j).toFun (x,t.val))) ∧
      ContinuousOn (v j) (D ×ˢ Ioo a (a+H)) ∧
      v j =ᵐ[volume.restrict (D ×ˢ Ioo a (a+H))] (u j) ∧
      PParabolic.IsPParabolic p (D ×ˢ Ioo a (a+H)) (v j) ∧
      ∀ w : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn w (D ×ˢ Ioo a (a+H)) →
        w =ᵐ[volume.restrict (D ×ˢ Ioo a (a+H))] (u j) →
        ∀ z ∈ D ×ˢ Ioo a (a+H), v j z = w z)
    (x₀ : PParabolic.Space n) (hx₀ : x₀ ∈ closure D) (ε : ℝ) (hε : 0 < ε) :
    dd42BottomLimitResult hn p hD hDb hH f hf F S u v x₀ hx₀ ε hε := by
  classical
  have hDne : D.Nonempty := by
    by_contra hne
    have hEmpty : D = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    simp [hEmpty] at hx₀
  let hbottom := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd33_bottom_barrier_sandwich hn p hD hDb hDne hH f hf F hconv S
    x₀ hx₀ (ε/3) (by positivity)
  obtain ⟨M,r,J₀,m,K,L,yₘ,hMpos,hMF,hMS,hr,hcompact,hfnear,
    hconvLate,hFnear,hmpos,hyₘP,hyr,hyₘQ,hmin,hK,hL,hSand⟩ := hbottom
  have hKpos : 0 < K := by
    apply lt_of_lt_of_le _ hK
    apply div_pos
    · positivity
    · exact hmpos
  have hK0 : 0 ≤ K := hKpos.le
  have hKleL : K ≤ L := (le_max_left _ _).trans hL
  have hLcoeff : (n : ℝ) * (K*(p.val/(p.val-1)))^(p.val-1) ≤ L :=
    (le_max_right _ _).trans hL
  have hbar := PParabolic.Dirichlet.Internal.Comparison.bottom_barrier_full_range p x₀ a K L hK0 hLcoeff
  let B := PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x₀ a K L
  have hBcont : Continuous B := by
    simpa only [B] using hbar.2.2.1
  have hBzero : B (x₀,a) = 0 := by
    simpa only [B] using hbar.2.2.2.1
  have hBnonneg : ∀ z ∈ D ×ˢ Ioo a (a+H), 0 ≤ B z := by
    intro z hz
    exact hbar.2.2.2.2 z hz.2.1.le
  let U : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo a (a+H)
  have hSandwich : ∀ j, J₀ ≤ j → ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H),
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        f (x₀,a) - ε/3 - B (x,t.val) ≤
            (S j).path.interior t x + (F j).toFun (x,t.val) ∧
          (S j).path.interior t x + (F j).toFun (x,t.val) ≤
            f (x₀,a) + ε/3 + B (x,t.val) := by
    intro j hj
    filter_upwards [(hSand j hj).1,(hSand j hj).2] with t hlo hhi
    filter_upwards [hlo,hhi] with x hlo hhi
    exact ⟨hlo,hhi⟩

  have hMeasure : (PParabolic.FunctionSpaces.spatialMeasure D).prod (volume.restrict (Ioo a (a+H))) =
      volume.restrict U := by
    simp only [U, PParabolic.FunctionSpaces.spatialMeasure, Measure.prod_restrict, Measure.volume_eq_prod]
  have hUmeas (j : ℕ) :
      AEStronglyMeasurable (u j)
        ((PParabolic.FunctionSpaces.spatialMeasure D).prod (volume.restrict (Ioo a (a+H)))) := by
    rw [hMeasure]
    exact (hPublicRep j).1.1.1
  have hShareTime (j : ℕ) : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H),
      (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => (S j).path.interior t x + (F j).toFun (x,t.val)) :=
    (hPublicRep j).2.1
  have hBoundSections (j : ℕ) :
      ∀ᵐ t ∂volume.restrict (Ioo a (a+H)),
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, |u j (x,t)| ≤ M := by
    have hBoundTime : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H),
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, |u j (x,t.val)| ≤ M := by
      filter_upwards [hShareTime j,
        Filter.Eventually.of_forall (fun t => hMS j (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))]
        with t hshare hbound
      filter_upwards [hshare,hbound] with x hshare hbound
      have hEq : u j (x,t.val) =
          (S j).path (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x + (F j).toFun (x,t.val) := by
        calc
          u j (x,t.val) = (S j).path.interior t x + (F j).toFun (x,t.val) := hshare
          _ = (S j).path (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x + (F j).toFun (x,t.val) := by
            simp only [PParabolic.FunctionSpaces.Evolution.HPath.interior, PParabolic.FunctionSpaces.Evolution.Time.toClosed]
      rw [hEq]
      exact hbound
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff
      (b := a) (T := a+H)
      (P := fun t => ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, |u j (x,t)| ≤ M)).mp hBoundTime
  have hBoundProduct (j : ℕ) :
      ∀ᵐ z ∂volume.restrict U, |u j z| ≤ M := by
    have hAbs : AEStronglyMeasurable (fun z => |u j z|)
        ((PParabolic.FunctionSpaces.spatialMeasure D).prod (volume.restrict (Ioo a (a+H)))) := by
      simpa only [Real.norm_eq_abs] using (hUmeas j).norm
    have hSectionsReal : ∀ᵐ t ∂volume.restrict (Ioo a (a+H)),
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, |u j (x,t)| ≤ M := hBoundSections j
    have hprod := dd42_ae_le_of_sections (PParabolic.FunctionSpaces.spatialMeasure D)
      (volume.restrict (Ioo a (a+H))) (fun z => |u j z|) (fun _ => M)
      hAbs aestronglyMeasurable_const hSectionsReal
    rw [← hMeasure]
    exact hprod
  have hSandwichSections (j : ℕ) (hj : J₀ ≤ j) :
      ∀ᵐ t ∂volume.restrict (Ioo a (a+H)),
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
          f (x₀,a) - ε/3 - B (x,t) ≤ u j (x,t) ∧
            u j (x,t) ≤ f (x₀,a) + ε/3 + B (x,t) := by
    have hSandTime := hSandwich j hj
    have hSectionsTime : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H),
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
          f (x₀,a) - ε/3 - B (x,t.val) ≤ u j (x,t.val) ∧
            u j (x,t.val) ≤ f (x₀,a) + ε/3 + B (x,t.val) := by
      filter_upwards [hShareTime j, hSandTime] with t hshare hs
      filter_upwards [hshare, hs] with x hshare hs
      have hEq : u j (x,t.val) =
          (S j).path.interior t x + (F j).toFun (x,t.val) := hshare
      rw [hEq]
      exact hs
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff
      (b := a) (T := a+H)
      (P := fun t => ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        f (x₀,a) - ε/3 - B (x,t) ≤ u j (x,t) ∧
          u j (x,t) ≤ f (x₀,a) + ε/3 + B (x,t))).mp hSectionsTime
  have hSandwichProduct (j : ℕ) (hj : J₀ ≤ j) :
      ∀ᵐ z ∂volume.restrict U,
        f (x₀,a) - ε/3 - B z ≤ u j z ∧
          u j z ≤ f (x₀,a) + ε/3 + B z := by
    have hLowCont : Continuous (fun z => f (x₀,a) - ε/3 - B z) :=
      continuous_const.sub hBcont
    have hHighCont : Continuous (fun z => f (x₀,a) + ε/3 + B z) :=
      continuous_const.add hBcont
    have hLow := dd42_ae_le_of_sections (PParabolic.FunctionSpaces.spatialMeasure D)
      (volume.restrict (Ioo a (a+H)))
      (fun z => f (x₀,a) - ε/3 - B z) (u j)
      hLowCont.aestronglyMeasurable (hUmeas j)
      ((hSandwichSections j hj).mono fun _ hs => hs.mono fun _ h => h.1)
    have hHigh := dd42_ae_le_of_sections (PParabolic.FunctionSpaces.spatialMeasure D)
      (volume.restrict (Ioo a (a+H))) (u j)
      (fun z => f (x₀,a) + ε/3 + B z)
      (hUmeas j) hHighCont.aestronglyMeasurable
      ((hSandwichSections j hj).mono fun _ hs => hs.mono fun _ h => h.2)
    rw [hMeasure] at hLow hHigh
    filter_upwards [hLow,hHigh] with z hzlo hzhi
    exact ⟨hzlo,hzhi⟩
  let J := J₀
  have hWeak : ∀ j, J ≤ j → PParabolic.IsWeakSolution p U (u j) := by
    intro j _hj
    exact (hPublicRep j).1
  have hUniformBound : ∃ C : ℝ, 0 ≤ C ∧
      ∀ j, J ≤ j → ∀ᵐ z ∂volume.restrict U, |u j z| ≤ C := by
    refine ⟨M,hMpos.le,?_⟩
    intro j _hj
    exact hBoundProduct j
  have hBnonneg' : ∀ z ∈ D ×ˢ Ioo a (a+H+0), 0 ≤ B z := by
    simpa only [add_zero] using hBnonneg
  have hWeak' : ∀ j, J ≤ j →
      PParabolic.IsWeakSolution p (D ×ˢ Ioo a (a+H+0)) (u j) := by
    simpa only [add_zero,U] using hWeak
  have hUniformBound' : ∃ C : ℝ, 0 ≤ C ∧
      ∀ j, J ≤ j → ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo a (a+H+0)), |u j z| ≤ C := by
    simpa only [add_zero,U] using hUniformBound
  have hSandwichProduct' : ∀ j, J ≤ j →
      ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo a (a+H+0)),
        f (x₀,a) - ε/3 - B z ≤ u j z ∧ u j z ≤ f (x₀,a) + ε/3 + B z := by
    simpa only [add_zero,U] using hSandwichProduct
  obtain ⟨vLocal,hRepLocal,_hPointLocal,hNear,_,_⟩ :=
    @PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd33_neighborhood_node n hn p D hD a (a+H) 0 f (x₀,a) (ε/3) u J B
      hBcont hBnonneg' hBzero hWeak' hUniformBound' hSandwichProduct'
  obtain ⟨N,hNopen,hNcenter,_hBN,hNbound⟩ := hNear (ε/3) (by positivity)
  refine ⟨?_,?_⟩
  · refine ⟨M,r,J₀,m,K,L,yₘ,B,hMpos,hMF,hMS,hr,hcompact,hmpos,
      hyₘP,hyr,hyₘQ,hmin,hK,hKpos,hKleL,hLcoeff,rfl,hbar.1,hBzero,hBnonneg,hSandwich⟩
  · refine ⟨J,N,hNopen,hNcenter,?_⟩
    intro j hj z hz
    have hz' : z ∈ N ∩ (D ×ˢ Ioo a (a+H+0)) := by
      simpa only [add_zero] using hz
    have hLocal := hNbound j hj z hz'
    have hSmall : ε/3 + ε/3 ≤ ε := by linarith
    have hEq : v j z = vLocal ⟨j,hj⟩ z := by
      exact ((hPublicRep j).2.2.2.2.2) (vLocal ⟨j,hj⟩)
        (by simpa only [add_zero] using (hRepLocal ⟨j,hj⟩).1)
        (by simpa only [add_zero,U] using (hRepLocal ⟨j,hj⟩).2.1)
        z (by simpa only [add_zero] using hz.2)
    rw [hEq]
    exact hLocal.trans hSmall

/-- The smooth boundary approximation gives lifts and boundary data; assuming each lift has a unique energy solution, the associated representatives satisfy the radial bottom limit. -/
private theorem dd42_bottom_limit_stage
    {n N : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (lo hi : Fin N → PParabolic.Space n)
    (hnondeg : ∀ j i, lo j i < hi j i)
    (hfaces : ∀ i, Function.Injective (fun q : Fin N × Bool =>
      if q.2 then hi q.1 i else lo q.1 i))
    (D : Set (PParabolic.Space n))
    (hDbox : D = ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j))
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (a b : ℝ) (hab : a < b)
    (f : {z : PParabolic.Space n × ℝ // z ∈
      (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a b)} → ℝ)
    (hf : Continuous f) :
    ∃ e : PParabolic.Space n × ℝ → ℝ,
      ∃ G : ℕ → PParabolic.Space n × ℝ → ℝ,
      ∃ F : ℕ → PParabolic.Existence.Replacement.SmoothLifting D a (a + ((b-a)+1)),
        Continuous e ∧
        (∀ z : {z : PParabolic.Space n × ℝ // z ∈
          (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a b)},
          e z = f z) ∧
        (∀ j, ContDiff ℝ (⊤ : ℕ∞) (G j)) ∧
        (∀ j, (F j).toFun = G j) ∧
        TendstoUniformlyOn G e atTop
          ((closure D ×ˢ ({a} : Set ℝ)) ∪
            (frontier D ×ˢ Icc a (a + ((b-a)+1)))) ∧
        ((∀ j, ∃ R : PParabolic.BoxUnionEnergySolution p hD hDb
            (by linarith : 0 < (b-a)+1) (F j),
          ∀ R' : PParabolic.BoxUnionEnergySolution p hD hDb
              (by linarith : 0 < (b-a)+1) (F j),
            ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+((b-a)+1)), R'.path t = R.path t) →
          ∃ S : ∀ j, PParabolic.BoxUnionEnergySolution p hD hDb
            (by linarith : 0 < (b-a)+1) (F j),
          ∃ M : ℝ, ∃ u v : ℕ → PParabolic.Space n × ℝ → ℝ,
            0 ≤ M ∧
            (∀ j, ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+((b-a)+1)),
              ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
                |(S j).path t x + (F j).toFun (x,t.val)| ≤ M) ∧
            b < a + ((b-a)+1) ∧
            (∀ j,
              PParabolic.IsWeakSolution p (D ×ˢ Ioo a (a+((b-a)+1))) (u j) ∧
              (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+((b-a)+1)),
                (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
                  (fun x => (S j).path.interior t x + (F j).toFun (x,t.val))) ∧
              ContinuousOn (v j) (D ×ˢ Ioo a (a+((b-a)+1))) ∧
              v j =ᵐ[volume.restrict (D ×ˢ Ioo a (a+((b-a)+1)))] (u j) ∧
              PParabolic.IsPParabolic p (D ×ˢ Ioo a (a+((b-a)+1))) (v j) ∧
              ∀ w : PParabolic.Space n × ℝ → ℝ,
                ContinuousOn w (D ×ˢ Ioo a (a+((b-a)+1))) →
                w =ᵐ[volume.restrict (D ×ˢ Ioo a (a+((b-a)+1)))] (u j) →
                ∀ z ∈ D ×ˢ Ioo a (a+((b-a)+1)), v j z = w z) ∧
            ∀ (x₀ : PParabolic.Space n) (hx₀ : x₀ ∈ closure D) (ε : ℝ) (hε : 0 < ε),
              (let P : Set (PParabolic.Space n × ℝ) :=
                (closure D ×ˢ ({a} : Set ℝ)) ∪
                  (frontier D ×ˢ Icc a (a+((b-a)+1)))
               let rho : PParabolic.Space n × ℝ → ℝ := fun y =>
                Real.sqrt (PParabolic.spatialLength (y.1-x₀)^2 + (y.2-a)^2)
               let Q : PParabolic.Space n × ℝ → ℝ := fun y =>
                PParabolic.spatialLength (y.1-x₀)^(p.val/(p.val-1)) + (y.2-a)
               (∃ M r J₀ m K L yₘ B,
                0 < M ∧
                (∀ j, ∀ z ∈ P, |(F j).toFun z| ≤ M) ∧
                (∀ j, ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+((b-a)+1)), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
                  |(S j).path t x + (F j).toFun (x,t.val)| ≤ M) ∧
                0 < r ∧ IsCompact {y | y ∈ P ∧ r ≤ rho y} ∧
                0 < m ∧ yₘ ∈ P ∧ r ≤ rho yₘ ∧ Q yₘ = m ∧
                (∀ y ∈ P, r ≤ rho y → m ≤ Q y) ∧
                (2*M + |f ⟨(x₀,a), Or.inl ⟨hx₀, by simp⟩⟩| + 1) / m ≤ K ∧
                0 < K ∧
                K ≤ L ∧
                (n : ℝ) * (K*(p.val/(p.val-1)))^(p.val-1) ≤ L ∧
                B = PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x₀ a K L ∧
                PParabolic.IsWeakSupersolution p univ B ∧
                B (x₀,a) = 0 ∧
                (∀ z ∈ D ×ˢ Ioo a (a+((b-a)+1)), 0 ≤ B z) ∧
                ∀ j, J₀ ≤ j → ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+((b-a)+1)),
                  ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
                    f ⟨(x₀,a), Or.inl ⟨hx₀, by simp⟩⟩ - ε/3 - B (x,t.val) ≤
                      (S j).path.interior t x + (F j).toFun (x,t.val) ∧
                    (S j).path.interior t x + (F j).toFun (x,t.val) ≤
                      f ⟨(x₀,a), Or.inl ⟨hx₀, by simp⟩⟩ + ε/3 + B (x,t.val)) ∧
                ∃ J : ℕ, ∃ (N : Set (PParabolic.Space n × ℝ)),
                  IsOpen N ∧ (x₀,a) ∈ N ∧
                  ∀ j (_hj : J ≤ j) z,
                    z ∈ N ∩ (D ×ˢ Ioo a (a+((b-a)+1))) →
                      |v j z - f ⟨(x₀,a), Or.inl ⟨hx₀, by simp⟩⟩| ≤ ε)) := by
  obtain ⟨e,G,F,he,hef,hG,hFtoFun,hUniform,hAfter⟩ :=
    PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd42_lateral_limit hn p lo hi hnondeg hfaces D hDbox hD hDb a b hab f hf
  refine ⟨e,G,F,he,hef,hG,hFtoFun,hUniform,?_⟩
  intro hDD12actual
  obtain ⟨S,M,u,v,hM,hBound,hbT,hPublicRep,_hLateral⟩ := hAfter hDD12actual
  refine ⟨S,M,u,v,hM,hBound,hbT,hPublicRep,?_⟩
  intro x₀ hx₀ ε hε
  have hH : 0 < (b-a)+1 := by linarith
  have hconv : ∀ δ : ℝ, 0 < δ → ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
      ∀ z ∈ (closure D ×ˢ ({a} : Set ℝ)) ∪
        (frontier D ×ˢ Icc a (a + ((b-a)+1))),
          |(F j).toFun z - e z| < δ := by
    intro δ hδ
    have hEv := (Metric.tendstoUniformlyOn_iff.mp hUniform) δ hδ
    obtain ⟨J,hJ⟩ := Filter.eventually_atTop.mp hEv
    refine ⟨J,?_⟩
    intro j hj z hz
    have hEq : (F j).toFun z = G j z := by exact congrFun (hFtoFun j) z
    rw [hEq]
    have hdist := hJ j hj z hz
    simpa only [Real.dist_eq, abs_sub_comm] using hdist
  have heBottom : e (x₀,a) = f ⟨(x₀,a), Or.inl ⟨hx₀, by simp⟩⟩ :=
    hef ⟨(x₀,a), Or.inl ⟨hx₀, by simp⟩⟩
  have hResult := dd42_bottom_limit_for_family hn p hD hDb hH e he.continuousOn F hconv S
    u v hPublicRep x₀ hx₀ ε hε
  simpa only [dd42BottomLimitResult, heBottom] using hResult

end Wiener.Resolutivity.Dirichlet
end
