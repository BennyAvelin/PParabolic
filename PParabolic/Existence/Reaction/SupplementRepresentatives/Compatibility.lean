/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.ConjugateExponent
public import PParabolic.Equation.Evolution.Equation
public import PParabolic.Equation.Evolution.ReactionSuperposition
public import PParabolic.FunctionSpaces.Sobolev.SobolevFoundations.JointRepresentatives
public import Mathlib.MeasureTheory.Integral.Prod
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.SupplementRepresentatives
end Wiener.Evolution.SupplementRepresentatives

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.Evolution.SupplementRepresentatives
variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}


private theorem ae_sections {Q : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → Prop}
    (h : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, Q y) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, Q (x,t) := by
  exact Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h)

private theorem product_eq_of_sections {E : Type*} [NormedAddCommGroup E]
    {f g : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → E}
    (hf : AEStronglyMeasurable f (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hg : AEStronglyMeasurable g (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (h : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, f (x,t) = g (x,t)) :
    f =ᵐ[PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T] g := by
  have hm : MeasurableSet {y | hf.mk f y = hg.mk g y} :=
    hf.stronglyMeasurable_mk.measurableSet_eq_fun hg.stronglyMeasurable_mk
  have hh : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      hf.mk f (x,t) = hg.mk g (x,t) := by
    filter_upwards [h, ae_sections hf.ae_eq_mk, ae_sections hg.ae_eq_mk] with t ht hft hgt
    filter_upwards [ht, hft, hgt] with x hx hfx hgx
    exact hfx.symm.trans (hx.trans hgx)
  have hmk : hf.mk f =ᵐ[PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T] hg.mk g :=
    (Measure.ae_prod_iff_ae_ae hm).2 ((Measure.ae_ae_comm hm).2 hh)
  exact hf.ae_eq_mk.trans (hmk.trans hg.ae_eq_mk.symm)

private theorem measurable_full_subset {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {P : α → Prop} (h : ∀ᵐ x ∂μ, P x) :
    ∃ S : Set α, MeasurableSet S ∧ μ Sᶜ = 0 ∧ ∀ x ∈ S, P x := by
  obtain ⟨N, hN, hm, hzero⟩ := exists_measurable_superset_of_null h
  refine ⟨Nᶜ, hm.compl, by simpa only [compl_compl] using hzero, ?_⟩
  intro x hx
  exact not_not.mp (fun hbad => hx (hN hbad))

/-- The supplied z-only pair is retained, including its original derivative. -/
theorem _root_.PParabolic.Existence.Internal.Evolution.SupplementRepresentatives.supplied_pair_compatible
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (u : PParabolic.FunctionSpaces.Evolution.HPath D b T) (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (_hz : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (_hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hshared : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (z t) = u.interior t)
    (hderiv : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp u d)
    (U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n)
    (hU : MemLp U p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hG : MemLp G p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => U (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((z t).scalarLp : PParabolic.Space n → ℝ) ∧
      (fun x => G (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((z t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n)) :
    PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p ho hb u z U G ∧
    PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp u d ∧
    ∃ S : Set (PParabolic.FunctionSpaces.Evolution.Time b T), MeasurableSet S ∧ PParabolic.FunctionSpaces.Evolution.timeMeasure b T Sᶜ = 0 ∧
      ∀ t ∈ S,
        (∃ hUt : MemLp (fun x => U (x,t)) 2 (PParabolic.FunctionSpaces.spatialMeasure D),
          hUt.toLp (fun x => U (x,t)) = u.interior t) ∧
        (fun x => G (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((z t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) := by

  have hsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => U (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (u.interior t : PParabolic.Space n → ℝ) ∧
      (fun x => G (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((z t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) := by
    filter_upwards [hsections, hshared] with t ht hshare
    refine ⟨ht.1.trans ?_, ht.2⟩
    exact (PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hp (z t)).symm.trans (by rw [hshare])
  refine ⟨⟨hU.aestronglyMeasurable, hG.aestronglyMeasurable, hsec⟩, hderiv, ?_⟩
  have hh : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (∃ hUt : MemLp (fun x => U (x,t)) 2 (PParabolic.FunctionSpaces.spatialMeasure D),
        hUt.toLp (fun x => U (x,t)) = u.interior t) ∧
      (fun x => G (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((z t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) := by
    filter_upwards [hsec] with t ht
    have hUt : MemLp (fun x => U (x,t)) 2 (PParabolic.FunctionSpaces.spatialMeasure D) :=
      (Lp.memLp (u.interior t)).ae_eq ht.1.symm
    exact ⟨⟨hUt, Lp.ext (hUt.coeFn_toLp.trans ht.1)⟩, ht.2⟩
  exact Wiener.Evolution.SupplementRepresentatives.measurable_full_subset hh

/-- One product equality set is fixed before every reaction, flux and clipped parameter. -/
theorem _root_.PParabolic.Existence.Internal.Evolution.SupplementRepresentatives.supplied_pairs_equality_set
    (u : PParabolic.FunctionSpaces.Evolution.HPath D b T) (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (U U' : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (G G' : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n)
    (hrep : PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p ho hb u z U G)
    (hrep' : PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p ho hb u z U' G') :
    ∃ E : Set (PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T), MeasurableSet E ∧
      PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T Eᶜ = 0 ∧ ∀ y ∈ E,
        U y = U' y ∧ G y = G' y ∧
        (∀ f : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ, f y.1 y.2 (U y) = f y.1 y.2 (U' y)) ∧
        PParabolic.Equation.pFlux p (G y) = PParabolic.Equation.pFlux p (G' y) ∧
        ∀ (a N : ℝ) (ψ : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
          (g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ),
          (0 ≤ U y ∧ U y ≤ a ∧ g y.1 y.2 (U y) = N * max (ψ y.1 y.2 - U y) 0) ↔
          (0 ≤ U' y ∧ U' y ≤ a ∧ g y.1 y.2 (U' y) = N * max (ψ y.1 y.2 - U' y) 0) := by

  have hU : U =ᵐ[PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T] U' :=
    Wiener.Evolution.SupplementRepresentatives.product_eq_of_sections hrep.1 hrep'.1 (by
      filter_upwards [hrep.2.2, hrep'.2.2] with t ht ht'
      exact ht.1.trans ht'.1.symm)
  have hG : G =ᵐ[PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T] G' :=
    Wiener.Evolution.SupplementRepresentatives.product_eq_of_sections hrep.2.1 hrep'.2.1 (by
      filter_upwards [hrep.2.2, hrep'.2.2] with t ht ht'
      exact ht.2.trans ht'.2.symm)
  obtain ⟨E, hm, he, hE⟩ := Wiener.Evolution.SupplementRepresentatives.measurable_full_subset (hU.and hG)
  refine ⟨E, hm, he, ?_⟩
  intro y hy
  obtain ⟨hu, hg⟩ := hE y hy
  refine ⟨hu, hg, ?_, congrArg (PParabolic.Equation.pFlux p) hg, ?_⟩
  · intro f
    rw [hu]
  · intro a N ψ g
    rw [hu]

/-- Actual arbitrary-pair weak, energy, slab and clipped transfer; the H path is unchanged. -/
theorem _root_.PParabolic.Existence.Internal.Evolution.SupplementRepresentatives.supplied_pairs_transfer
    (u : PParabolic.FunctionSpaces.Evolution.HPath D b T) (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (U U' : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (G G' : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n)
    (hrep : PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p ho hb u z U G)
    (hrep' : PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p ho hb u z U' G') :
    (U =ᵐ[PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T] U') ∧ (G =ᵐ[PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T] G') ∧
    (∀ g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ,
      (PParabolic.FunctionSpaces.Evolution.HasEnergyIdentity p g u U G ↔ PParabolic.FunctionSpaces.Evolution.HasEnergyIdentity p g u U' G')) ∧
    (∀ g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ, ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
      (∫ τ, ∫ x, ‖G (x,τ)‖ ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) =
        (∫ τ, ∫ x, ‖G' (x,τ)‖ ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
      (∫ τ, ∫ x, g x τ (U (x,τ)) * U (x,τ) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) =
        (∫ τ, ∫ x, g x τ (U' (x,τ)) * U' (x,τ) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t)) ∧
    (∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ,
      ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
        (∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,τ))) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
          (∫ x, inner ℝ (PParabolic.Equation.pFlux p (G' (x,τ))) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) ∧
        (∫ x, g x τ (U (x,τ)) * v.scalarLp x ∂PParabolic.FunctionSpaces.spatialMeasure D) =
          (∫ x, g x τ (U' (x,τ)) * v.scalarLp x ∂PParabolic.FunctionSpaces.spatialMeasure D)) ∧
    (∀ (a N : ℝ) (ψ : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
      (g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ),
      (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
        0 ≤ U y ∧ U y ≤ a ∧ g y.1 y.2 (U y) = N * max (ψ y.1 y.2 - U y) 0) ↔
      (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
        0 ≤ U' y ∧ U' y ≤ a ∧ g y.1 y.2 (U' y) = N * max (ψ y.1 y.2 - U' y) 0)) := by

  obtain ⟨E, hm, hE, hpoint⟩ := PParabolic.Existence.Internal.Evolution.SupplementRepresentatives.supplied_pairs_equality_set u z U U' G G' hrep hrep'
  have hmem : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, y ∈ E := by
    exact hE
  have hu : U =ᵐ[PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T] U' := hmem.mono fun y hy => (hpoint y hy).1
  have hg : G =ᵐ[PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T] G' := hmem.mono fun y hy => (hpoint y hy).2.1
  have hs : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      U (x,τ) = U' (x,τ) ∧ G (x,τ) = G' (x,τ) := Wiener.Evolution.SupplementRepresentatives.ae_sections (hu.and hg)
  have hslab : ∀ g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ, ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
      (∫ τ, ∫ x, ‖G (x,τ)‖ ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) =
        (∫ τ, ∫ x, ‖G' (x,τ)‖ ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
      (∫ τ, ∫ x, g x τ (U (x,τ)) * U (x,τ) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) =
        (∫ τ, ∫ x, g x τ (U' (x,τ)) * U' (x,τ) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := by
    intro g s t
    have hsr := hs.filter_mono (ae_mono (Measure.restrict_le_self (μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
      (s := PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t)))
    constructor
    · apply integral_congr_ae
      filter_upwards [hsr] with τ hτ
      apply integral_congr_ae
      filter_upwards [hτ] with x hx
      rw [hx.2]
    · apply integral_congr_ae
      filter_upwards [hsr] with τ hτ
      apply integral_congr_ae
      filter_upwards [hτ] with x hx
      rw [hx.1]
  refine ⟨hu, hg, ?_, hslab, ?_, ?_⟩
  · intro g
    constructor
    · intro he s t hst
      have hi := he s t hst
      rw [(hslab g s t).1, (hslab g s t).2] at hi
      exact hi
    · intro he s t hst
      have hi := he s t hst
      rw [(hslab g s t).1, (hslab g s t).2]
      exact hi
  · filter_upwards [hs] with τ hτ
    intro g v
    constructor
    · apply integral_congr_ae
      filter_upwards [hτ] with x hx
      rw [hx.2]
    · apply integral_congr_ae
      filter_upwards [hτ] with x hx
      rw [hx.1]
  · intro a N ψ g
    apply Filter.eventually_congr
    filter_upwards [hu] with y hy
    rw [hy]

/-- Physical energy densities need only the original scalar Lp and gradient Lp. -/
theorem _root_.PParabolic.Existence.Internal.Evolution.SupplementRepresentatives.energy_densities_integrable
    (hDbounded : Bornology.IsBounded D)
    {M : ℝ} (g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ)
    (hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T M g)
    (U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n)
    (hU : MemLp U p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hG : MemLp G p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)) :
    Integrable U (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
    Integrable (fun y => ‖G y‖ ^ p.val) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
    Integrable (fun y => g y.1 y.2 (U y) * U y) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
    (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
      Integrable (fun τ => ∫ x, ‖G (x,τ)‖ ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
      Integrable (fun τ => ∫ x, g x τ (U (x,τ)) * U (x,τ) ∂PParabolic.FunctionSpaces.spatialMeasure D)
        (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t)) := by

  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hDbounded.measure_lt_top.ne
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    inferInstanceAs (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have hgrad : Integrable (fun y => ‖G y‖ ^ p.val) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    simpa only [PParabolic.Exponent.q_toReal] using hG.integrable_norm_rpow p.q_ne_zero ENNReal.ofReal_ne_top
  have hreact : Integrable (fun y => g y.1 y.2 (U y) * U y) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    ((PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction.Internal.comp_memLp (hg := hg) hDbounded hU.aestronglyMeasurable p.dual.q)).integrable_mul hU
  refine ⟨hU.integrable (Fact.out : 1 ≤ p.q), hgrad, hreact, ?_⟩
  intro s t
  exact ⟨hgrad.integral_prod_right.mono_measure Measure.restrict_le_self,
    hreact.integral_prod_right.mono_measure Measure.restrict_le_self⟩
end Wiener.Evolution.SupplementRepresentatives
