/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Resolutivity.Dirichlet.OrderedLiftComparison.EnergySolution
public import PParabolic.Dirichlet.BoxUnion.LateralFaceBarrier
public import PParabolic.Equation.Weak.OpenDomain
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import PParabolic.Dirichlet.BoxUnion.BarrierSandwich.Lateral
import PParabolic.Dirichlet.BoxUnion.BarrierSandwich.Bottom
import PParabolic.Obstacle.Resolutivity.Dirichlet.BarrierSandwich.NeighborhoodGraphEnergy
import PParabolic.Dirichlet.BoxUnion.BarrierSandwich.LiftBound
import PParabolic.Dirichlet.BoxUnion.BottomPowerFluxBarrier
import PParabolic.Equation.Weak.CarrierAdapters
import Mathlib.Tactic
import PParabolic.Supersolutions.Capacity.CompactRieszMeasure
import PParabolic.Supersolutions.LocalRestriction
import PParabolic.Obstacle.Reduction.BoundedReduction
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

@[expose] public section
noncomputable section
open Wiener MeasureTheory Set Filter
open scoped ENNReal Topology
open Wiener.Evolution Wiener.Replacement Wiener.LocalEnergy.Weak
namespace Wiener.Resolutivity.Dirichlet

private theorem dd33_barrier_source {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (lo hi : PParabolic.Space n) (hbox : ∀ i, lo i < hi i)
    {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ)
    (f : PParabolic.Space n × ℝ → ℝ)
    (F : ℕ → PParabolic.Existence.Replacement.SmoothLifting (PParabolic.Analysis.Comparison.spatialBox lo hi) a (a + ((b-a)+δ)))
    (S : ∀ j, PParabolic.BoxUnionEnergySolution p (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi)
      ((PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact lo hi).isBounded.subset subset_closure)
      (by linarith : 0 < (b-a)+δ) (F j))
    (hf : ContinuousOn f ((closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ ({a} : Set ℝ)) ∪
      (frontier (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a (b+δ))))
    (hconv : ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
      ∀ z ∈ (closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ ({a} : Set ℝ)) ∪
        (frontier (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a (b+δ)),
        |(F j).toFun z - f z| < ε)
    (ζ : PParabolic.Space n × ℝ)
    (hζ : ζ ∈ (closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ ({a} : Set ℝ)) ∪
      (frontier (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a (b+δ)))
    (_hζtime : ζ.2 < b+δ) (ε : ℝ) (hε : 0 < ε) :
    ∃ J : ℕ, ∃ B : PParabolic.Space n × ℝ → ℝ,
      Continuous B ∧ B ζ = 0 ∧
      (∀ z ∈ PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ Ioo a (a+((b-a)+δ)), 0 ≤ B z) ∧
      PParabolic.IsWeakSupersolution p (PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ Ioo a (a+((b-a)+δ))) B ∧
      (∃ M : ℝ, 0 ≤ M ∧ ∀ j, J ≤ j → ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+((b-a)+δ)),
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Analysis.Comparison.spatialBox lo hi),
          |(S j).path.interior t x + (F j).toFun (x,t.val)| ≤ M) ∧
      ∀ j, J ≤ j → ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+((b-a)+δ)),
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Analysis.Comparison.spatialBox lo hi),
          f ζ - ε - B (x,t.val) ≤ (S j).path.interior t x + (F j).toFun (x,t.val) ∧
          (S j).path.interior t x + (F j).toFun (x,t.val) ≤ f ζ + ε + B (x,t.val) := by
  classical
  let D := PParabolic.Analysis.Comparison.spatialBox lo hi
  let H := (b-a)+δ
  have hH : 0 < H := by dsimp [H]; linarith
  have hT : a+H = b+δ := by dsimp [H]; ring
  have hne : D.Nonempty := ⟨fun i => (lo i+hi i)/2, fun i =>
    ⟨left_lt_add_div_two.mpr (hbox i), add_div_two_lt_right.mpr (hbox i)⟩⟩
  have hf' : ContinuousOn f ((closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a (a+H))) := by
    simpa only [hT] using hf
  have hconv' : ∀ e : ℝ, 0 < e → ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
      ∀ z ∈ (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a (a+H)),
        |(F j).toFun z-f z| < e := by simpa only [hT] using hconv
  by_cases hzbot : ζ.2 = a
  · have hζeq : (ζ.1,a) = ζ := Prod.ext rfl hzbot.symm
    have hx : ζ.1 ∈ closure D := by
      rcases hζ with hz | hz
      · exact hz.1
      · exact frontier_subset_closure hz.1
    obtain ⟨Mb,r,J,m,K,L,ym,hMb,hMFb,hMSb,hr,hcompact,hfnear,hconvlate,hFnear,
      hm,hyP,hyr,hyQ,hmin,hK,hL,hsand⟩ := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd33_bottom_barrier_sandwich hn p
      (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi)
      ((PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact lo hi).isBounded.subset subset_closure)
      hne hH f hf' F hconv' S ζ.1 hx ε hε
    have hKpos : 0 ≤ K := by
      have : 0 ≤ (2*Mb + |f (ζ.1,a)| + 1)/m :=
        div_nonneg (by positivity) (le_of_lt hm)
      exact this.trans hK
    have hLB : (n : ℝ) * (K*(p.val/(p.val-1)))^(p.val-1) ≤ L :=
      (le_max_right _ _).trans hL
    have hb := PParabolic.Dirichlet.Internal.Comparison.bottom_barrier_full_range p ζ.1 a K L hKpos hLB
    let B := PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p ζ.1 a K L
    have hBweak : PParabolic.IsWeakSupersolution p (D ×ˢ Ioo a (a+H)) B :=
      PParabolic.IsWeakSupersolution.restrict_open p univ (D ×ˢ Ioo a (a+H)) isOpen_univ
        ((PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi).prod isOpen_Ioo) (subset_univ _) B hb.1
    refine ⟨J,B,hb.2.2.1,?_,?_,hBweak,⟨Mb,hMb.le,?_⟩,?_⟩
    · simpa only [hζeq] using hb.2.2.2.1
    · intro z hz
      exact hb.2.2.2.2 z hz.2.1.le
    · intro j hj
      exact Filter.Eventually.of_forall (fun t => hMSb j (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
    · intro j hj
      have h := hsand j hj
      filter_upwards [h.1,h.2] with t ht₁ ht₂
      filter_upwards [ht₁,ht₂] with x hx₁ hx₂
      simpa only [B, PParabolic.Equation.Internal.Comparison.bottomPowerBarrier, hζeq, PParabolic.FunctionSpaces.Evolution.HPath.interior] using And.intro hx₁ hx₂
  · have hlat : ζ.1 ∈ frontier D ∧ a < ζ.2 ∧ ζ.2 ≤ b+δ := by
      rcases hζ with hz | hz
      · exfalso; exact hzbot (by simpa using hz.2)
      · exact ⟨hz.1, lt_of_le_of_ne hz.2.1 (Ne.symm hzbot), hz.2.2⟩
    obtain ⟨Ml,J,r,cap,c,m,zmin,L,A,hMl,hMF1,hMS1,hr,hnear1,hcap,hcap0,hcapPos,
      hcapfar,hzerounique,hcapdiv,hc,hm,hcompact,hzP,hzr,hmval,hmin,hratio,hmax,hA,
      hcond,hweak,hbottom,hcomplement,horders,hinitial,hsand⟩ :=
      PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.DD33_lateral_boundary_sandwich p lo hi hbox hab hδ f F S hf ζ.1 ζ.2 hlat.1
        hlat.2.1 hlat.2.2 ε hε hconv
    have hL : 0 ≤ L := by
      have hnum : 0 ≤ 2*Ml+|f (ζ.1,ζ.2)|+1 := by positivity
      exact (div_nonneg hnum hm.le).trans hratio
    have hcapNonneg : ∀ x ∈ closure D, 0 ≤ cap x := by
      intro x hx
      by_cases hx0 : x = ζ.1
      · simp [hx0,hcap0]
      · exact (hcapPos x hx hx0).le
    let B : PParabolic.Space n × ℝ → ℝ := fun z => A*cap z.1+L*|z.2-ζ.2|
    have hBcont : Continuous B :=
      (continuous_const.mul (hcap.continuous.comp continuous_fst)).add
        (continuous_const.mul ((continuous_snd.sub continuous_const).abs))
    have hB0 : B ζ = 0 := by simp [B,hcap0]
    have hBn : ∀ z ∈ D ×ˢ Ioo a (a+H), 0 ≤ B z := by
      intro z hz
      exact add_nonneg (mul_nonneg hA (hcapNonneg z.1 (subset_closure hz.1)))
        (mul_nonneg hL (abs_nonneg _))
    exact ⟨J,B,hBcont,hB0,hBn,hweak,⟨Ml,hMl.le,fun j _ => hMS1 j⟩,hsand⟩

/-- The single-box boundary sandwich and neighborhood estimates for energy
paths and one barrier independent of the late index. -/
private theorem dd33_boundary_sandwich_neighborhood {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (lo hi : PParabolic.Space n) (hbox : ∀ i, lo i < hi i)
    {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ)
    (f : PParabolic.Space n × ℝ → ℝ)
    (F : ℕ → PParabolic.Existence.Replacement.SmoothLifting (PParabolic.Analysis.Comparison.spatialBox lo hi) a (a + ((b-a)+δ)))
    (S : ∀ j, PParabolic.BoxUnionEnergySolution p (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi)
      ((PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact lo hi).isBounded.subset subset_closure)
      (by linarith : 0 < (b-a)+δ) (F j))
    (hf : ContinuousOn f ((closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ ({a} : Set ℝ)) ∪
      (frontier (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a (b+δ))))
    (hconv : ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
      ∀ z ∈ (closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ ({a} : Set ℝ)) ∪
        (frontier (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a (b+δ)),
        |(F j).toFun z - f z| < ε)
    (ζ : PParabolic.Space n × ℝ)
    (hζ : ζ ∈ (closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ ({a} : Set ℝ)) ∪
      (frontier (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a (b+δ)))
    (hζtime : ζ.2 < b+δ) (ε : ℝ) (hε : 0 < ε) :
    let D := PParabolic.Analysis.Comparison.spatialBox lo hi
    let H := (b-a)+δ
    let U := D ×ˢ Ioo a (a+H)
    ∃ (J : ℕ) (B : PParabolic.Space n × ℝ → ℝ) (N : Set (PParabolic.Space n × ℝ))
      (u : ℕ → PParabolic.Space n × ℝ → ℝ) (g : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
      (v : {j : ℕ // J ≤ j} → PParabolic.Space n × ℝ → ℝ),
      Continuous B ∧ B ζ = 0 ∧ (∀ z ∈ U, 0 ≤ B z) ∧
      PParabolic.IsWeakSupersolution p U B ∧ IsOpen N ∧ ζ ∈ N ∧
      (∀ z ∈ N, B z < 1) ∧
      (∀ j (hj : J ≤ j), ∀ z ∈ N ∩ U, |v ⟨j,hj⟩ z-f ζ| ≤ ε+1) ∧
      (∀ j, PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a (a+H) (u j) (g j) ∧
        PParabolic.IsWeakSolution p U (u j) ∧ PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U (u j) (g j) ∧
        ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H),
          (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            (fun x => (S j).path.interior t x+(F j).toFun (x,t.val)) ∧
          (fun x => g j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p (F j) (S j).correction t) ∧
      (∀ j : {j : ℕ // J ≤ j}, ContinuousOn (v j) U ∧
        v j =ᵐ[volume.restrict U] u j.val ∧
        ∀ w : PParabolic.Space n × ℝ → ℝ, ContinuousOn w U →
          w =ᵐ[volume.restrict U] u j.val → ∀ z ∈ U, v j z = w z) ∧
      (∀ j (_hj : J ≤ j), ∀ᵐ z ∂volume.restrict U,
        f ζ-ε-B z ≤ u j z ∧ u j z ≤ f ζ+ε+B z) ∧
      (∀ j (hj : J ≤ j), ∀ z ∈ U,
        f ζ-ε-B z ≤ v ⟨j,hj⟩ z ∧ v ⟨j,hj⟩ z ≤ f ζ+ε+B z) ∧
      (∀ η : ℝ, 0 < η → ∃ Nη : Set (PParabolic.Space n × ℝ), IsOpen Nη ∧ ζ ∈ Nη ∧
        (∀ z ∈ Nη, B z < η) ∧ ∀ j (hj : J ≤ j), ∀ z ∈ Nη ∩ U,
          |v ⟨j,hj⟩ z-f ζ| ≤ ε+η) ∧
      (∀ j (hj : J ≤ j) η, 0 < η →
        Filter.limsup (fun z => ((|v ⟨j,hj⟩ z-f ζ| : ℝ) : EReal))
          (𝓝[U] ζ) ≤ ((ε+η : ℝ) : EReal)) ∧
      ∀ j (hj : J ≤ j), Filter.limsup (fun z => ((|v ⟨j,hj⟩ z-f ζ| : ℝ) : EReal))
        (𝓝[U] ζ) ≤ (ε : EReal) := by
  classical
  let D := PParabolic.Analysis.Comparison.spatialBox lo hi
  let H := (b-a)+δ
  let U := D ×ˢ Ioo a (a+H)
  have hH : 0 < H := by dsimp [H]; linarith
  obtain ⟨J,B,hBc,hB0,hBn,hBw,hbound,hsand⟩ :=
    dd33_barrier_source hn p lo hi hbox hab hδ f F S hf hconv ζ hζ hζtime ε hε
  obtain ⟨u,g,v,hsource,hrep,hpoint,hnear,heta,hlim⟩ :=
    PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd33_neighborhood_graph_energy hn p (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi)
      ((PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact lo hi).isBounded.subset subset_closure)
      hH F S f ζ ε J B hBc hBn hB0 hbound hsand
  obtain ⟨N,hNo,hNζ,hBN,hNbound⟩ := hnear 1 zero_lt_one
  have hUo : IsOpen U := (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi).prod isOpen_Ioo
  have hAE : ∀ j (hj : J ≤ j), ∀ᵐ z ∂volume.restrict U,
      f ζ-ε-B z ≤ u j z ∧ u j z ≤ f ζ+ε+B z := by
    intro j hj
    filter_upwards [(hrep ⟨j,hj⟩).2.1, ae_restrict_mem hUo.measurableSet] with z hz hzU
    simpa only [hz] using hpoint j hj z hzU
  exact ⟨J,B,N,u,g,v,hBc,hB0,hBn,hBw,hNo,hNζ,hBN,hNbound,hsource,hrep,hAE,hpoint,hnear,heta,hlim⟩

/-- Boundary sandwich and neighborhood estimates. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd33_boundary_sandwich {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (lo hi : PParabolic.Space n) (hbox : ∀ i, lo i < hi i)
    {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ)
    (f : PParabolic.Space n × ℝ → ℝ)
    (F : ℕ → PParabolic.Existence.Replacement.SmoothLifting (PParabolic.Analysis.Comparison.spatialBox lo hi) a (a + ((b-a)+δ)))
    (S : ∀ j, PParabolic.BoxUnionEnergySolution p (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi)
      ((PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact lo hi).isBounded.subset subset_closure)
      (by linarith : 0 < (b-a)+δ) (F j))
    (hf : ContinuousOn f ((closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ ({a} : Set ℝ)) ∪
      (frontier (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a (b+δ))))
    (hconv : ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
      ∀ z ∈ (closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ ({a} : Set ℝ)) ∪
        (frontier (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a (b+δ)),
        |(F j).toFun z - f z| < ε)
    (ζ : PParabolic.Space n × ℝ)
    (hζ : ζ ∈ (closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ ({a} : Set ℝ)) ∪
      (frontier (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a (b+δ)))
    (hζtime : ζ.2 < b+δ) (ε : ℝ) (hε : 0 < ε) :
    let D := PParabolic.Analysis.Comparison.spatialBox lo hi
    let H := (b-a)+δ
    let U := D ×ˢ Ioo a (a+H)
    ∃ (J : ℕ) (B : PParabolic.Space n × ℝ → ℝ) (N : Set (PParabolic.Space n × ℝ))
      (u : ℕ → PParabolic.Space n × ℝ → ℝ) (g : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
      (v : {j : ℕ // J ≤ j} → PParabolic.Space n × ℝ → ℝ),
      Continuous B ∧ B ζ = 0 ∧ (∀ z ∈ U, 0 ≤ B z) ∧
      PParabolic.IsWeakSupersolution p U B ∧ IsOpen N ∧ ζ ∈ N ∧
      (∀ z ∈ N, B z < 1) ∧
      (∀ j (hj : J ≤ j), ∀ z ∈ N ∩ U, |v ⟨j,hj⟩ z-f ζ| ≤ ε+1) ∧
      (∀ j, PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a (a+H) (u j) (g j) ∧
        PParabolic.IsWeakSolution p U (u j) ∧ PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U (u j) (g j) ∧
        ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H),
          (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            (fun x => (S j).path.interior t x+(F j).toFun (x,t.val)) ∧
          (fun x => g j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p (F j) (S j).correction t) ∧
      (∀ j : {j : ℕ // J ≤ j}, ContinuousOn (v j) U ∧
        v j =ᵐ[volume.restrict U] u j.val ∧
        ∀ w : PParabolic.Space n × ℝ → ℝ, ContinuousOn w U →
          w =ᵐ[volume.restrict U] u j.val → ∀ z ∈ U, v j z = w z) ∧
      (∀ j (_hj : J ≤ j), ∀ᵐ z ∂volume.restrict U,
        f ζ-ε-B z ≤ u j z ∧ u j z ≤ f ζ+ε+B z) ∧
      (∀ j (hj : J ≤ j), ∀ z ∈ U,
        f ζ-ε-B z ≤ v ⟨j,hj⟩ z ∧ v ⟨j,hj⟩ z ≤ f ζ+ε+B z) ∧
      (∀ η : ℝ, 0 < η → ∃ Nη : Set (PParabolic.Space n × ℝ), IsOpen Nη ∧ ζ ∈ Nη ∧
        (∀ z ∈ Nη, B z < η) ∧ ∀ j (hj : J ≤ j), ∀ z ∈ Nη ∩ U,
          |v ⟨j,hj⟩ z-f ζ| ≤ ε+η) ∧
      (∀ j (hj : J ≤ j) η, 0 < η →
        Filter.limsup (fun z => ((|v ⟨j,hj⟩ z-f ζ| : ℝ) : EReal))
          (𝓝[U] ζ) ≤ ((ε+η : ℝ) : EReal)) ∧
      ∀ j (hj : J ≤ j), Filter.limsup (fun z => ((|v ⟨j,hj⟩ z-f ζ| : ℝ) : EReal))
        (𝓝[U] ζ) ≤ (ε : EReal) := by
  exact Wiener.Resolutivity.Dirichlet.dd33_boundary_sandwich_neighborhood hn p lo hi hbox hab hδ f F S hf hconv ζ hζ hζtime ε hε

end Wiener.Resolutivity.Dirichlet
end
