/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.Balayage
public import PParabolic.GeneralReference.CapacityDatum
public import PParabolic.GeneralReference.Continuation
public import PParabolic.GeneralReference.MaxObstacle
public import PParabolic.GeneralReference.ParabolicCapacity
public import PParabolic.GeneralReference.ReferenceCylinder
import PParabolic.GeneralReference.Capacity.ExistsPotentialUnionSubLe.SmoothingInputs
import PParabolic.GeneralReference.Capacity.ExistsPotentialUnionSubLe.SourceCapacityMass
import PParabolic.GeneralReference.Continuation.CapacitaryMeasureContinuation
public import PParabolic.Obstacle.Penalty.ClippedLiteralEquivalence
import PParabolic.Boundary.Necessity.DifferenceSmoothing.Completion
import Mathlib.Tactic

/-! Penalty smoothing for the potential union estimate. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.haveILetI false
noncomputable section
open Set MeasureTheory Filter PParabolic.GeneralReference
open scoped ENNReal Topology

namespace PParabolic.Internal.TierC
namespace ExistsPotentialUnionSubLe

private theorem penalty_ae_eq_of_sections
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {b T : ℝ}
    {U V : PParabolic.Space n × ℝ → ℝ}
    {GU GV : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hU : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T U GU)
    (hV : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V GV)
    (hsections : ∀ᵐ t ∂volume.restrict (Ioo b T),
      (fun x => U (x,t)) =ᵐ[volume.restrict D] (fun x => V (x,t))) :
    U =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T] V := by
  let μ : Measure (PParabolic.Space n) := volume.restrict D
  let ν : Measure ℝ := volume.restrict (Ioo b T)
  have hmeasure :
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T = μ.prod ν := by
    dsimp [μ, ν, PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure]
  have hUm : AEStronglyMeasurable U (μ.prod ν) := by
    rw [← hmeasure]
    exact hU.value_memLp.aestronglyMeasurable
  have hVm : AEStronglyMeasurable V (μ.prod ν) := by
    rw [← hmeasure]
    exact hV.value_memLp.aestronglyMeasurable
  have hmksections : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, hUm.mk U (x,t) = hVm.mk V (x,t) := by
    filter_upwards [hsections,
      PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hUm.ae_eq_mk,
      PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hVm.ae_eq_mk]
      with t ht hUk hVk
    filter_upwards [ht, hUk, hVk] with x htx huk hvk
    exact huk.symm.trans (htx.trans hvk)
  have hset : MeasurableSet {y : PParabolic.Space n × ℝ |
      hUm.mk U y = hVm.mk V y} :=
    measurableSet_eq_fun hUm.stronglyMeasurable_mk.measurable
      hVm.stronglyMeasurable_mk.measurable
  have hmk : hUm.mk U =ᵐ[μ.prod ν] hVm.mk V := by
    exact (Measure.ae_prod_iff_ae_ae hset).2
      ((Measure.ae_ae_comm hset).mpr hmksections)
  rw [hmeasure]
  exact hUm.ae_eq_mk.trans (hmk.trans hVm.ae_eq_mk.symm)

private theorem penalty_representatives_eq
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {b T : ℝ} (hbt : b < T) (N : ℕ)
    (ψ : PParabolic.Space n × ℝ → ℝ)
    (path₁ path₂ : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (u v : PParabolic.Space n × ℝ → ℝ)
    (G₁ G₂ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hsol₁ : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
      hD hDb hp hbt 0
      (fun x t s => (N : ℝ) * max (ψ (x, t.val) - s) 0) path₁)
    (huniq₂ : ∀ w, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
      hD hDb hp hbt 0
      (fun x t s => (N : ℝ) * max (ψ (x, t.val) - s) 0) w → w = path₂)
    (hcont₁ : ContinuousOn u (closure D ×ˢ Icc b T))
    (hcont₂ : ContinuousOn v (closure D ×ˢ Icc b T))
    (hsec₁ : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (PParabolic.FunctionSpaces.Evolution.HPath.interior path₁ t : PParabolic.Space n → ℝ))
    (hsec₂ : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => v (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (PParabolic.FunctionSpaces.Evolution.HPath.interior path₂ t : PParabolic.Space n → ℝ))
    (henergy₁ : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u G₁)
    (henergy₂ : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T v G₂) :
    ∀ z ∈ PParabolic.spaceTimeCylinder D b T, u z = v z := by
  have hpath : path₁ = path₂ := huniq₂ path₁ hsol₁
  have hsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => v (x,t.val)) := by
    filter_upwards [hsec₁, hsec₂] with t h₁ h₂
    calc
      (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          PParabolic.FunctionSpaces.Evolution.HPath.interior path₁ t := h₁
      _ =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          PParabolic.FunctionSpaces.Evolution.HPath.interior path₂ t := by rw [hpath]
      _ =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => v (x,t.val)) := h₂.symm
  have hsections' : ∀ᵐ t ∂volume.restrict (Ioo b T),
      (fun x => u (x,t)) =ᵐ[volume.restrict D] (fun x => v (x,t)) := by
    apply (ae_restrict_iff_subtype measurableSet_Ioo).mpr
    simpa only [PParabolic.FunctionSpaces.Evolution.timeMeasure,
      PParabolic.FunctionSpaces.spatialMeasure] using hsections
  have hae := penalty_ae_eq_of_sections henergy₁ henergy₂ hsections'
  have hvol : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T =
      volume.restrict (PParabolic.spaceTimeCylinder D b T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
      Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  rw [hvol] at hae
  have hopen : IsOpen (PParabolic.spaceTimeCylinder D b T) := hD.prod isOpen_Ioo
  have hcont₁' : ContinuousOn u (PParabolic.spaceTimeCylinder D b T) :=
    hcont₁.mono (by
      intro z hz
      exact ⟨subset_closure hz.1, ⟨le_of_lt hz.2.1, le_of_lt hz.2.2⟩⟩)
  have hcont₂' : ContinuousOn v (PParabolic.spaceTimeCylinder D b T) :=
    hcont₂.mono (by
      intro z hz
      exact ⟨subset_closure hz.1, ⟨le_of_lt hz.2.1, le_of_lt hz.2.2⟩⟩)
  have hEq := Measure.eqOn_open_of_ae_eq hae hopen hcont₁' hcont₂'
  exact hEq

/-- Choose one exponent-dependent smoothing constant. For every continuous source pair, its fixed balayage representatives satisfy the post-source pointwise bound and finite-slab integrable slice-capacity estimate. Decay starts after `max Q.bottom tstar`; slice bounds cover each finite cylinder from `Q.bottom`. (manuscript, `thm:removal`) -/
theorem penalty_smoothing
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (Q : ReferenceCylinder n) (h : ℝ) (hh : 0 < h)
      (ψ φ : ObstacleDatum Q.domain Q.bottom)
      (_hψ : Continuous ψ.function) (_hφ : Continuous φ.function)
      (_hψh : ∀ y, ψ.function y ≤ h) (_hφh : ∀ y, φ.function y ≤ h)
      (F : Set (PParabolic.Space n × ℝ)) (hF : IsCompact F)
      (hFQ : F ⊆ cylinder Q) (_hφF : tsupport φ.function ⊆ F)
      (tstar : ℝ) (_htime : ∀ y ∈ tsupport φ.function, y.2 ≤ tstar),
      let d : PParabolic.GeneralReference.CapacityDatum n :=
        { toReferenceCylinder := Q
          height := h
          compactSet := F
          height_pos := hh
          isCompact := hF
          subset := hFQ }
      let cap := PParabolic.GeneralReference.parabolicCapacity hn p (Or.inr hp) d
      ∃ Uψ Uχ : PParabolic.Space n × ℝ → ℝ,
        (∀ z : continuation Q.domain Q.bottom,
          (Uψ z.val : EReal) = PParabolic.GeneralReference.balayage p Q.domain Q.bottom ψ z ∧
          (Uχ z.val : EReal) =
            PParabolic.GeneralReference.balayage p Q.domain Q.bottom (maxObstacle ψ φ) z) ∧
        (∀ z : continuation Q.domain Q.bottom,
          max Q.bottom tstar < z.val.2 →
          0 ≤ Uχ z.val - Uψ z.val ∧
          Uχ z.val - Uψ z.val ≤ min h
            (C * cap.toReal ^ (p.val / ((n : ℝ) * (p.val - 2) + p.val)) *
              (z.val.2 - max Q.bottom tstar) ^
                (-(n : ℝ) / ((n : ℝ) * (p.val - 2) + p.val)))) ∧
        ∀ T : ℝ, Q.bottom < T →
          ∀ᵐ t ∂volume.restrict (Ioo Q.bottom T),
            Integrable (fun x => Uχ (x,t) - Uψ (x,t))
              (volume.restrict Q.domain.carrier) ∧
            (∫ x in Q.domain.carrier, Uχ (x,t) - Uψ (x,t)) ≤ cap.toReal := by
  classical
  obtain ⟨C, hC, hsmooth⟩ := PParabolic.difference_smoothing_degenerate hn p hp
  refine ⟨C, hC, ?_⟩
  intro Q h hh ψ φ hψ hφ hψh hφh F hF hFQ hφF tstar htime
  let d : PParabolic.GeneralReference.CapacityDatum n :=
    { toReferenceCylinder := Q
      height := h
      compactSet := F
      height_pos := hh
      isCompact := hF
      subset := hFQ }
  let cap := PParabolic.GeneralReference.parabolicCapacity hn p (Or.inr hp) d
  obtain ⟨Uψ, hUψ, hcanonicalψ, Uχ, hUχ, hcanonicalχ, _hcapNonneg,
      Q₀, hQdom, hQbottom, hQtop, hψQ₀, hχQ₀, hpE,
      pathsE, pathsF, pathsU, u, z, v, GE, GF, GU,
      hsolution, hcompat, hbounds, henergy, hintegrable, hcomparison, hlate⟩ :=
    PParabolic.Internal.TierC.ExistsPotentialUnionSubLe.smoothing_inputs hn p hp Q h hh ψ φ hψ hφ
      hψh hφh F hF hFQ hφF tstar htime
  let ψ₀ : ObstacleDatum Q₀.domain Q₀.bottom :=
    { function := ψ.function
      nonneg := ψ.nonneg
      bounded := ψ.bounded
      compactSupport := ψ.compactSupport
      support_subset := by simpa only [hQdom, hQbottom] using ψ.support_subset }
  let φ₀ : ObstacleDatum Q₀.domain Q₀.bottom :=
    { function := φ.function
      nonneg := φ.nonneg
      bounded := φ.bounded
      compactSupport := φ.compactSupport
      support_subset := by simpa only [hQdom, hQbottom] using φ.support_subset }
  let χ₀ := PParabolic.GeneralReference.maxObstacle ψ₀ φ₀
  have hχcont : Continuous χ₀.function := by
    change Continuous (fun y => max (ψ.function y) (φ.function y))
    exact hψ.max hφ
  have hχbound : ∀ y, χ₀.function y ≤ h := by
    intro y
    change max (ψ.function y) (φ.function y) ≤ h
    exact max_le (hψh y) (hφh y)
  obtain ⟨hpEψ, pathsP, up, Gp, Up, Hp, νp, μp, Bp, hbaseP⟩ :=
    PParabolic.Internal.TierC.exists_penalty_family_degenerate hn p hp Q₀ h hh.le
      ψ₀ hψ (by simpa only [ψ₀] using hψQ₀) hψh
  obtain ⟨hpEχ, pathsV, vp, Gv, Vp, Hv, νv, μv, Bv, hbaseV⟩ :=
    PParabolic.Internal.TierC.exists_penalty_family_degenerate hn p hp Q₀ h hh.le
      χ₀ hχcont (by simpa [χ₀, φ₀, ψ₀, PParabolic.GeneralReference.maxObstacle] using hχQ₀)
      hχbound
  rcases hbaseP with ⟨hsolP, huniqP, hcompatP, hrestP⟩
  rcases hrestP with ⟨_, _, hboundsP, _, hUpcont, _, hUpbal, huniformP, hafterP⟩
  rcases hafterP with ⟨_, henergyP, _⟩
  rcases hbaseV with ⟨hsolV, huniqV, hcompatV, hrestV⟩
  rcases hrestV with ⟨_, _, hboundsV, _, hVpcont, _, hVbal, huniformV, hafterV⟩
  rcases hafterV with ⟨_, henergyV, _⟩
  have hstartEq : max tstar Q₀.bottom = max Q.bottom tstar := by
    rw [hQbottom, max_comm]
  have hsameP (j : ℕ) (T : ℝ) (hT : Q₀.bottom < T) :
      ∀ y ∈ PParabolic.spaceTimeCylinder Q₀.domain.carrier Q₀.bottom T,
        u j y = up j y := by
    apply penalty_representatives_eq hn p Q₀.domain.geometry.1
      Q₀.domain.geometry.2.2.1 (PParabolic.old_energy_exponent_bridge hn hp)
      hT (j + 1) ψ.function (pathsE j T hT) (pathsP j T hT)
      (u j) (up j) (GE j) (Gp j)
    · have hactual := PParabolic.Obstacle.Internal.Evolution.Penalty.literal_solution_of_clipped_solution
        hn p Q₀.domain.geometry.1 Q₀.domain.geometry.2.2.1 hpE hT h (le_of_lt hh)
        (j + 1) ψ.function hψ (fun y => ⟨ψ.nonneg y, hψh y⟩)
        (pathsE j T hT) ((hsolution j T hT).1)
      simpa only [PParabolic.IsCauchyDirichletSolution] using hactual.2
    · intro w hw
      have hw' := huniqP j T hT w
      simpa only [ψ₀] using hw' hw
    · exact (hcompat j T hT).1.1
    · exact (hcompatP j T hT).1
    · exact (hcompat j T hT).1.2
    · exact (hcompatP j T hT).2
    · exact (henergy j T hT).1
    · exact henergyP j T hT
  have hsameV (j : ℕ) (T : ℝ) (hT : Q₀.bottom < T) :
      ∀ y ∈ PParabolic.spaceTimeCylinder Q₀.domain.carrier Q₀.bottom T,
        v j y = vp j y := by
    apply penalty_representatives_eq hn p Q₀.domain.geometry.1
      Q₀.domain.geometry.2.2.1 (PParabolic.old_energy_exponent_bridge hn hp)
      hT (j + 1) χ₀.function (pathsU j T hT) (pathsV j T hT)
      (v j) (vp j) (GU j) (Gv j)
    · have hactual := PParabolic.Obstacle.Internal.Evolution.Penalty.literal_solution_of_clipped_solution
        hn p Q₀.domain.geometry.1 Q₀.domain.geometry.2.2.1 hpEχ hT h
        (le_of_lt hh) (j + 1) χ₀.function hχcont
        (fun y => ⟨le_max_of_le_left (ψ.nonneg y), hχbound y⟩)
        (pathsU j T hT) ((hsolution j T hT).2.2)
      simpa only [PParabolic.IsCauchyDirichletSolution, χ₀, φ₀, ψ₀,
        PParabolic.GeneralReference.maxObstacle] using hactual.2
    · intro w hw
      have hw' := huniqV j T hT w
      simpa only [χ₀, φ₀, ψ₀, PParabolic.GeneralReference.maxObstacle] using hw' hw
    · exact (hcompat j T hT).2.2.1
    · exact (hcompatV j T hT).1
    · exact (hcompat j T hT).2.2.2
    · exact (hcompatV j T hT).2
    · exact (henergy j T hT).2.2
    · exact henergyV j T hT
  have hUpEq (y : PParabolic.Space n × ℝ)
      (hy : y ∈ continuation Q₀.domain Q₀.bottom) : Up y = Uψ y := by
    have hyQ : y ∈ continuation Q.domain Q.bottom := by
      simpa only [hQdom, hQbottom] using hy
    have hbal := hUpbal y hy
    have hreal : Up y = Uψ y := by
      apply EReal.coe_injective
      calc
        (Up y : EReal) =
            PParabolic.GeneralReference.balayage p Q₀.domain Q₀.bottom ψ₀
              ⟨y, hy⟩ := hbal
        _ = PParabolic.GeneralReference.balayage p Q.domain Q.bottom ψ
              ⟨y, hyQ⟩ := by
                simp [PParabolic.GeneralReference.balayage, ψ₀, hQdom, hQbottom]
        _ = (Uψ y : EReal) := (hUψ ⟨y, hyQ⟩).symm
    exact hreal
  have hVpEq (y : PParabolic.Space n × ℝ)
      (hy : y ∈ continuation Q₀.domain Q₀.bottom) : Vp y = Uχ y := by
    have hyQ : y ∈ continuation Q.domain Q.bottom := by
      simpa only [hQdom, hQbottom] using hy
    have hbal := hVbal y hy
    have hreal : Vp y = Uχ y := by
      apply EReal.coe_injective
      calc
        (Vp y : EReal) =
            PParabolic.GeneralReference.balayage p Q₀.domain Q₀.bottom χ₀
              ⟨y, hy⟩ := hbal
        _ = PParabolic.GeneralReference.balayage p Q.domain Q.bottom
              (maxObstacle ψ φ) ⟨y, hyQ⟩ := by
                simp [PParabolic.GeneralReference.balayage, χ₀, φ₀, ψ₀,
                  PParabolic.GeneralReference.maxObstacle, hQdom, hQbottom]
        _ = (Uχ y : EReal) := (hUχ ⟨y, hyQ⟩).symm
    exact hreal
  have hseqP (y : PParabolic.Space n × ℝ)
      (hy : y ∈ continuation Q₀.domain Q₀.bottom) :
      Tendsto (fun j => u j y) atTop (𝓝 (Uψ y)) := by
    let T := max (max tstar Q₀.bottom) y.2 + 1
    have hT : Q₀.bottom < T := by
      dsimp [T]
      calc
        Q₀.bottom ≤ max tstar Q₀.bottom := le_max_right _ _
        _ ≤ max (max tstar Q₀.bottom) y.2 := le_max_left _ _
        _ < max (max tstar Q₀.bottom) y.2 + 1 := by linarith
    have hyT : y ∈ PParabolic.spaceTimeCylinder Q₀.domain.carrier Q₀.bottom T := by
      rcases hy with ⟨hyD, hyb⟩
      change y.1 ∈ Q₀.domain.carrier ∧ y.2 ∈ Ioo Q₀.bottom T
      exact ⟨hyD, ⟨hyb, by dsimp [T]; linarith [le_max_right (max tstar Q₀.bottom) y.2]⟩⟩
    have hUniform := huniformP {y} isCompact_singleton (by simp [hy])
    have hlimit : Tendsto (fun j => up j y) atTop (𝓝 (Up y)) :=
      hUniform.tendsto_at (by simp)
    have heq : ∀ j, u j y = up j y := fun j => hsameP j T hT y hyT
    have hlimU := hlimit.congr' (Eventually.of_forall fun j => (heq j).symm)
    simpa only [hUpEq y hy] using hlimU
  have hseqV (y : PParabolic.Space n × ℝ)
      (hy : y ∈ continuation Q₀.domain Q₀.bottom) :
      Tendsto (fun j => v j y) atTop (𝓝 (Uχ y)) := by
    let T := max (max tstar Q₀.bottom) y.2 + 1
    have hT : Q₀.bottom < T := by
      dsimp [T]
      calc
        Q₀.bottom ≤ max tstar Q₀.bottom := le_max_right _ _
        _ ≤ max (max tstar Q₀.bottom) y.2 := le_max_left _ _
        _ < max (max tstar Q₀.bottom) y.2 + 1 := by linarith
    have hyT : y ∈ PParabolic.spaceTimeCylinder Q₀.domain.carrier Q₀.bottom T := by
      rcases hy with ⟨hyD, hyb⟩
      change y.1 ∈ Q₀.domain.carrier ∧ y.2 ∈ Ioo Q₀.bottom T
      exact ⟨hyD, ⟨hyb, by dsimp [T]; linarith [le_max_right (max tstar Q₀.bottom) y.2]⟩⟩
    have hUniform := huniformV {y} isCompact_singleton (by simp [hy])
    have hlimit : Tendsto (fun j => vp j y) atTop (𝓝 (Vp y)) :=
      hUniform.tendsto_at (by simp)
    have heq : ∀ j, v j y = vp j y := fun j => hsameV j T hT y hyT
    have hlimV := hlimit.congr' (Eventually.of_forall fun j => (heq j).symm)
    simpa only [hVpEq y hy] using hlimV
  refine ⟨Uψ, Uχ, ?_, ?_, ?_⟩
  · exact fun z => ⟨hUψ z, hUχ z⟩
  · intro z hz
    have hy0 : z.val ∈ continuation Q₀.domain Q₀.bottom := by
      simpa only [hQdom, hQbottom] using z.property
    have hUlim := hseqP z.val hy0
    have hVlim := hseqV z.val hy0
    have horder := le_of_tendsto_of_tendsto hUlim hVlim
      (Eventually.of_forall fun j => (hcomparison j z.val hy0).1)
    have hboundUlo := le_of_tendsto_of_tendsto
      (show Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) from tendsto_const_nhds)
      hUlim (Eventually.of_forall fun j => (hbounds j z.val hy0).1)
    have hboundUhi := le_of_tendsto_of_tendsto hUlim
      (show Tendsto (fun _ : ℕ => h) atTop (𝓝 h) from tendsto_const_nhds)
      (Eventually.of_forall fun j => (hbounds j z.val hy0).2.1)
    have hboundVhi := le_of_tendsto_of_tendsto hVlim
      (show Tendsto (fun _ : ℕ => h) atTop (𝓝 h) from tendsto_const_nhds)
      (Eventually.of_forall fun j => (hbounds j z.val hy0).2.2.2.2.2)
    have hcap : cap.toReal ^ (p.val / ((n : ℝ) * (p.val - 2) + p.val)) ≥ 0 := by
      positivity
    let T := z.val.2 + 1
    have hT : max Q.bottom tstar < T := by dsimp [T]; linarith [hz]
    have hT₀ : max tstar Q₀.bottom < T := by
      rw [hstartEq]
      exact hT
    have hdecayAll : ∀ j, v j z.val - u j z.val ≤
        C * cap.toReal ^ (p.val / ((n : ℝ) * (p.val - 2) + p.val)) *
          (z.val.2 - max Q.bottom tstar) ^
            (-(n : ℝ) / ((n : ℝ) * (p.val - 2) + p.val)) := by
      intro j
      let a := max tstar Q₀.bottom
      have hT' : a < T := by simpa [a, hstartEq] using hT₀
      have hlatej := hlate j T hT'
      rcases hlatej with ⟨huE, hvE, hL2, hbound, htrace, hres, hmass, hMdata, hcan⟩
      rcases hMdata with ⟨M, rfl, hMnonneg, hMbound⟩
      have hsm := hsmooth Q₀.domain.carrier Q₀.domain.geometry.1
        a T hT' (u j) (v j) (GE j) (GU j) huE hvE hL2 hbound htrace hres
        cap.toReal hMnonneg hMbound
      have hrep : ∀ q : PParabolic.spaceTimeCylinder Q₀.domain.carrier a T,
          PParabolic.pastEssLiminf (PParabolic.spaceTimeCylinder Q₀.domain.carrier a T)
              (u j) q = (u j q.val : EReal) ∧
          PParabolic.pastEssLiminf (PParabolic.spaceTimeCylinder Q₀.domain.carrier a T)
              (v j) q = (v j q.val : EReal) := by
        intro q
        rcases hcan q with ⟨⟨huPast, _⟩, hvPast, _⟩
        exact ⟨huPast.symm, hvPast.symm⟩
      have hzO : z.val ∈ PParabolic.spaceTimeCylinder Q₀.domain.carrier a T := by
        rcases hy0 with ⟨hzD, hzb⟩
        change z.val.1 ∈ Q₀.domain.carrier ∧ z.val.2 ∈ Ioo a T
        refine ⟨hzD, ?_⟩
        constructor
        · simpa [a, hstartEq] using hz
        · dsimp [T]
          linarith
      have hpoint := hsm.2 hrep
        (⟨z.val, hzO⟩ : ↥(PParabolic.spaceTimeCylinder Q₀.domain.carrier a T))
      simpa [a, hstartEq] using hpoint
    have hdecay := le_of_tendsto_of_tendsto
      (hVlim.sub hUlim)
      (show Tendsto (fun _ : ℕ =>
          C * cap.toReal ^ (p.val / ((n : ℝ) * (p.val - 2) + p.val)) *
            (z.val.2 - max Q.bottom tstar) ^
              (-(n : ℝ) / ((n : ℝ) * (p.val - 2) + p.val))) atTop
          (𝓝 (C * cap.toReal ^ (p.val / ((n : ℝ) * (p.val - 2) + p.val)) *
            (z.val.2 - max Q.bottom tstar) ^
              (-(n : ℝ) / ((n : ℝ) * (p.val - 2) + p.val)))) from tendsto_const_nhds)
      (Eventually.of_forall hdecayAll)
    have htrivial : Uχ z.val - Uψ z.val ≤ h := by linarith
    refine ⟨sub_nonneg.mpr horder, ?_⟩
    exact le_min htrivial hdecay
  · intro T hT
    have hTbase : Q₀.bottom < T := by simpa only [hQbottom] using hT
    let μ : Measure (PParabolic.Space n) := volume.restrict Q₀.domain.carrier
    haveI : IsFiniteMeasure μ :=
      isFiniteMeasure_restrict.mpr Q₀.domain.geometry.2.2.1.measure_lt_top.ne
    have hcapFinite : cap < ⊤ :=
      (PParabolic.Internal.TierC.capacitaryMeasure_continuation hn p (Or.inr hp) d).2.2.2.2
    have hsourceMass := PParabolic.Internal.TierC.ExistsPotentialUnionSubLe.source_capacity_mass
      hn p hp Q h hh ψ φ hψ hφ hψh hφh F hF hFQ hφF Q₀ hQdom hQbottom hQtop hψQ₀ hχQ₀
      hpE pathsE pathsF pathsU u z v GE GF GU hsolution hcompat hbounds henergy
      hintegrable (fun j y hy => (hcomparison j y hy).1)
      (fun j y hy => (hcomparison j y hy).2.1)
    have hMassAll : ∀ᵐ t ∂volume.restrict (Ioo Q₀.bottom T), ∀ j,
        (∫⁻ x in Q₀.domain.carrier,
          ENNReal.ofReal (v j (x,t) - u j (x,t))) ≤ ENNReal.ofReal cap.toReal := by
      apply ae_all_iff.mpr
      intro j
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hsliceMass⟩ := hsourceMass j
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [ENNReal.ofReal_toReal (ne_of_lt hcapFinite)]
      have hclosed : t ∈ Icc Q₀.bottom T := ⟨ht.1.le, ht.2.le⟩
      simpa only [PParabolic.FunctionSpaces.spatialMeasure, cap, d] using
        (hsliceMass T hTbase t hclosed).2.2
    have hresult : ∀ᵐ t ∂volume.restrict (Ioo Q₀.bottom T),
        Integrable (fun x => Uχ (x,t) - Uψ (x,t))
            (volume.restrict Q₀.domain.carrier) ∧
          (∫ x in Q₀.domain.carrier, Uχ (x,t) - Uψ (x,t)) ≤ cap.toReal := by
      filter_upwards [hMassAll, ae_restrict_mem measurableSet_Ioo] with t hMassAll ht
      have htime (x : PParabolic.Space n) (hx : x ∈ Q₀.domain.carrier) :
          (x,t) ∈ continuation Q₀.domain Q₀.bottom := by
        exact ⟨hx, ht.1⟩
      let fseq : ℕ → PParabolic.Space n → ℝ≥0∞ := fun j x =>
        ENNReal.ofReal (v j (x,t) - u j (x,t))
      have hmeas : ∀ j, AEMeasurable (fseq j) μ := by
        intro j
        have hcontU : ContinuousOn (fun x => u j (x,t)) Q₀.domain.carrier := by
          have hmap : ContinuousOn (fun x : PParabolic.Space n => (x,t))
              Q₀.domain.carrier := continuousOn_id.prodMk continuousOn_const
          exact ((hcompat j T hTbase).1.1).comp
            hmap (by intro x hx; exact ⟨subset_closure hx,
              ⟨ht.1.le, ht.2.le⟩⟩)
        have hcontV : ContinuousOn (fun x => v j (x,t)) Q₀.domain.carrier := by
          have hmap : ContinuousOn (fun x : PParabolic.Space n => (x,t))
              Q₀.domain.carrier := continuousOn_id.prodMk continuousOn_const
          exact ((hcompat j T hTbase).2.2.1).comp
            hmap (by intro x hx; exact ⟨subset_closure hx,
              ⟨ht.1.le, ht.2.le⟩⟩)
        have hreal : AEStronglyMeasurable
            (fun x => v j (x,t) - u j (x,t)) μ :=
          (hcontV.sub hcontU).aestronglyMeasurable Q₀.domain.geometry.1.measurableSet
        exact ENNReal.continuous_ofReal.measurable.comp_aemeasurable hreal.aemeasurable
      have hconv (x : PParabolic.Space n) (hx : x ∈ Q₀.domain.carrier) :
          Tendsto (fun j => fseq j x) atTop
            (𝓝 (ENNReal.ofReal (Uχ (x,t) - Uψ (x,t)))) := by
        have hy := htime x hx
        have hseq := (hseqV (x,t) hy).sub (hseqP (x,t) hy)
        have hcont : Continuous ENNReal.ofReal := ENNReal.continuous_ofReal
        change Tendsto (fun j => ENNReal.ofReal (v j (x,t) - u j (x,t))) atTop
          (𝓝 (ENNReal.ofReal (Uχ (x,t) - Uψ (x,t))))
        exact hcont.continuousAt.tendsto.comp hseq
      have hFatou := lintegral_liminf_le' (μ := μ) (u := atTop) hmeas
      have hlin : (∫⁻ x in Q₀.domain.carrier,
          ENNReal.ofReal (Uχ (x,t) - Uψ (x,t))) ≤ ENNReal.ofReal cap.toReal := by
        calc
          _ = ∫⁻ x, Filter.liminf (fun j => fseq j x) atTop ∂μ := by
            apply lintegral_congr_ae
            filter_upwards [ae_restrict_mem Q₀.domain.geometry.1.measurableSet] with x hx
            exact (hconv x hx).liminf_eq.symm
          _ ≤ Filter.liminf (fun j => ∫⁻ x, fseq j x ∂μ) atTop := hFatou
          _ ≤ ENNReal.ofReal cap.toReal :=
            liminf_le_of_frequently_le' (Frequently.of_forall fun j => hMassAll j)
      have hcontUp : ContinuousOn (fun x => Up (x,t)) Q₀.domain.carrier := by
        have hmap : ContinuousOn (fun x : PParabolic.Space n => (x,t))
            Q₀.domain.carrier := continuousOn_id.prodMk continuousOn_const
        exact hUpcont.comp hmap (by intro x hx; exact ⟨subset_closure hx,
          ht.1.le⟩)
      have hcontU : ContinuousOn (fun x => Uψ (x,t)) Q₀.domain.carrier := by
        apply ContinuousOn.congr (f := fun x => Up (x,t)) hcontUp
        intro x hx
        exact (hUpEq (x,t) (htime x hx)).symm
      have hcontVp : ContinuousOn (fun x => Vp (x,t)) Q₀.domain.carrier := by
        have hmap : ContinuousOn (fun x : PParabolic.Space n => (x,t))
            Q₀.domain.carrier := continuousOn_id.prodMk continuousOn_const
        exact hVpcont.comp hmap (by intro x hx; exact ⟨subset_closure hx,
          ht.1.le⟩)
      have hcontV : ContinuousOn (fun x => Uχ (x,t)) Q₀.domain.carrier := by
        apply ContinuousOn.congr (f := fun x => Vp (x,t)) hcontVp
        intro x hx
        exact (hVpEq (x,t) (htime x hx)).symm
      have hmeaslim : AEStronglyMeasurable (fun x => Uχ (x,t) - Uψ (x,t)) μ :=
        (hcontV.sub hcontU).aestronglyMeasurable Q₀.domain.geometry.1.measurableSet
      have hnonneg : ∀ x ∈ Q₀.domain.carrier, 0 ≤ Uχ (x,t) - Uψ (x,t) := by
        intro x hx
        have hy := htime x hx
        have horder := le_of_tendsto_of_tendsto (hseqP (x,t) hy) (hseqV (x,t) hy)
          (Eventually.of_forall fun j => (hcomparison j (x,t) hy).1)
        exact sub_nonneg.mpr horder
      have hupper : ∀ x ∈ Q₀.domain.carrier,
          ‖Uχ (x,t) - Uψ (x,t)‖ ≤ h := by
        intro x hx
        have hy := htime x hx
        have h0 := le_of_tendsto_of_tendsto tendsto_const_nhds
          (hseqP (x,t) hy) (Eventually.of_forall fun j => (hbounds j (x,t) hy).1)
        have hh := le_of_tendsto_of_tendsto (hseqV (x,t) hy) tendsto_const_nhds
          (Eventually.of_forall fun j => (hbounds j (x,t) hy).2.2.2.2.2)
        rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg x hx)]
        linarith [h0, hh]
      have hupperAE : ∀ᵐ x ∂μ, ‖Uχ (x,t) - Uψ (x,t)‖ ≤ h := by
        filter_upwards [ae_restrict_mem Q₀.domain.geometry.1.measurableSet] with x hx
        exact hupper x hx
      have hint : Integrable (fun x => Uχ (x,t) - Uψ (x,t)) μ :=
        Integrable.of_bound hmeaslim h hupperAE
      have hnonnegAE : ∀ᵐ x ∂μ, 0 ≤ Uχ (x,t) - Uψ (x,t) := by
        filter_upwards [ae_restrict_mem Q₀.domain.geometry.1.measurableSet] with x hx
        exact hnonneg x hx
      have hrealId := ofReal_integral_eq_lintegral_ofReal hint
        hnonnegAE
      have hrealBound := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp (by
        rw [hrealId]
        exact hlin)
      exact ⟨hint, hrealBound⟩
    simpa only [hQbottom, hQdom, cap, d] using hresult

end ExistsPotentialUnionSubLe

end PParabolic.Internal.TierC

end
