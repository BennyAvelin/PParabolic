/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.TimeDependent.HPathJointRepresentatives
public import PParabolic.Equation.Evolution.ReactionSuperposition
public import PParabolic.FunctionSpaces.GelfandTriple.GelfandEnergyLimit
public import PParabolic.Equation.Operator.Euler.FluxCalculus
public import PParabolic.FunctionSpaces.TimeDependent.DerivativeSub
public import PParabolic.Equation.Operator.Reaction.ReactionPrimitive
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.IsBoundedNonincreasingReaction
end Wiener.Evolution.IsBoundedNonincreasingReaction
namespace Wiener.Evolution.IsEvolutionWitness
end Wiener.Evolution.IsEvolutionWitness


/-! Difference testing in the original weak solution class.
The joint fields used below are constructed internally from the source profiles.
No energy identity or additional representative is assumed.
-/

public section
noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal Topology ContDiff
namespace Wiener.Evolution
variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T M : ℝ}
  {g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ}

/-- The all-scalar source conditions hold on one common spatial set at almost
 every time. This permits tests depending on both solution profiles.
-/
theorem _root_.PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction.Internal.ae_time_scalar_conditions
    (hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T M g) (hD : Bornology.IsBounded D) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      Continuous (g x t) ∧ (∀ s : ℝ, |g x t s| ≤ M) ∧ Antitone (g x t) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hD.measure_lt_top.ne
  exact ae_ae_of_ae_prod
    ((measurePreserving_swap (μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b T) (ν := PParabolic.FunctionSpaces.spatialMeasure D)).quasiMeasurePreserving.ae
      (PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction.Internal.ae_scalar_conditions (hg := hg)))

/-- Original H and V profiles give spatial L² reaction sections internally.
The real source bound is unchanged, including null spatial domains.
-/
theorem _root_.PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction.Internal.ae_time_reaction_memLp
    (hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T M g)
    (u : PParabolic.FunctionSpaces.Evolution.HPath D b T) (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hz : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      MemLp (fun x => g x t (u.interior t x)) 2 (PParabolic.FunctionSpaces.spatialMeasure D) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨U, G, hrep, _, _⟩ := PParabolic.FunctionSpaces.Internal.Evolution.exists_joint_representatives u z hz
  have hm := (hg.1.comp_aestronglyMeasurable hrep.1).prodMk_right
  filter_upwards [hm, hrep.2.2, (PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction.Internal.ae_time_scalar_conditions (hg := hg) hb)]
    with t ht hrep htcond
  have hm' : AEStronglyMeasurable (fun x => g x t (u.interior t x))
      (PParabolic.FunctionSpaces.spatialMeasure D) := ht.congr (hrep.1.mono fun x hx => congrArg (g x t) hx)
  apply MemLp.of_bound hm' |M|
  filter_upwards [htcond] with x hx
  exact (hx.2.1 _).trans (le_abs_self M)

/-- Subtract the two actual PDEs on their common all-V time set, and use
 linearity of the genuine spatial Lp classes to test with the V difference.
-/
private theorem IsEvolutionWitness.ae_difference_pairing_identity
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T M g)
    {u₁ u₂ : PParabolic.FunctionSpaces.Evolution.HPath D b T}
    {z₁ z₂ : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    {d₁ d₂ : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (h₁ : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp g u₁ z₁ d₁)
    (h₂ : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp g u₂ z₂ d₂) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (d₁ t - d₂ t) (z₁ t - z₂ t) +
        (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z₁ t).gradientLp x) -
          PParabolic.Equation.pFlux p ((z₂ t).gradientLp x))
          ((z₁ t).gradientLp x - (z₂ t).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        ∫ x, (g x t (u₁.interior t x) - g x t (u₂.interior t x)) *
          (u₁.interior t x - u₂.interior t x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
  filter_upwards [h₁.2.2.1, h₂.2.2.1, h₁.2.2.2.2, h₂.2.2.2.2,
    (PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction.Internal.ae_time_reaction_memLp (hg := hg) u₁ z₁ h₁.1),
    (PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction.Internal.ae_time_reaction_memLp (hg := hg) u₂ z₂ h₂.1)] with t hJ₁ hJ₂ he₁ he₂ hr₁ hr₂
  let v := z₁ t - z₂ t
  have hvg : (v.gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => (z₁ t).gradientLp x - (z₂ t).gradientLp x := by
    rw [show v.gradientLp = (z₁ t).gradientLp - (z₂ t).gradientLp from
      PParabolic.FunctionSpaces.DirichletSpace.gradientLp_sub _ _]
    exact Lp.coeFn_sub _ _
  have hvH : PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v = u₁.interior t - u₂.interior t := by
    rw [PParabolic.FunctionSpaces.DirichletSpace.toValueLp_sub, hJ₁, hJ₂]
  have hvx : (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => u₁.interior t x - u₂.interior t x := by
    rw [hvH]
    exact Lp.coeFn_sub _ _
  have hflux :
      (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z₁ t).gradientLp x)) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) -
      (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z₂ t).gradientLp x)) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z₁ t).gradientLp x) - PParabolic.Equation.pFlux p ((z₂ t).gradientLp x))
        ((z₁ t).gradientLp x - (z₂ t).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    rw [← integral_sub (PParabolic.Equation.Internal.integrable_pFlux_inner p (Lp.memLp _) (Lp.memLp _))
      (PParabolic.Equation.Internal.integrable_pFlux_inner p (Lp.memLp _) (Lp.memLp _))]
    apply integral_congr_ae
    filter_upwards [hvg] with x hx
    rw [← inner_sub_left, hx]
  have hreaction :
      (∫ x, g x t (u₁.interior t x) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) x ∂PParabolic.FunctionSpaces.spatialMeasure D) -
      (∫ x, g x t (u₂.interior t x) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) x ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      ∫ x, (g x t (u₁.interior t x) - g x t (u₂.interior t x)) *
        (u₁.interior t x - u₂.interior t x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    have hi₁ : Integrable (fun x => g x t (u₁.interior t x) *
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) x) (PParabolic.FunctionSpaces.spatialMeasure D) :=
      hr₁.integrable_mul (Lp.memLp (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v))
    have hi₂ : Integrable (fun x => g x t (u₂.interior t x) *
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) x) (PParabolic.FunctionSpaces.spatialMeasure D) :=
      hr₂.integrable_mul (Lp.memLp (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v))
    rw [← integral_sub hi₁ hi₂]
    apply integral_congr_ae
    filter_upwards [hvx] with x hx
    rw [← sub_mul, hx]
  have he := congrArg₂ (fun a b : ℝ => a - b) (he₁ v) (he₂ v)
  rw [← hflux, ← hreaction]
  change d₁ t v - d₂ t v + _ = _
  linarith only [he]

/-- Actual p-flux monotonicity and the original reaction sign yield the
 dissipative dual pairing, for the full range p>1.
-/
theorem _root_.PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness.ae_difference_pairing_nonpos
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T M g)
    {u₁ u₂ : PParabolic.FunctionSpaces.Evolution.HPath D b T}
    {z₁ z₂ : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    {d₁ d₂ : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (h₁ : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp g u₁ z₁ d₁)
    (h₂ : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp g u₂ z₂ d₂) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (d₁ t - d₂ t) (z₁ t - z₂ t) ≤ 0 := by
  filter_upwards [(Wiener.Evolution.IsEvolutionWitness.ae_difference_pairing_identity (h₁ := h₁) hp hg h₂),
    (PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction.Internal.ae_time_scalar_conditions (hg := hg) hb)] with t he hc
  have hflux : 0 ≤ ∫ x, inner ℝ
      (PParabolic.Equation.pFlux p ((z₁ t).gradientLp x) - PParabolic.Equation.pFlux p ((z₂ t).gradientLp x))
      ((z₁ t).gradientLp x - (z₂ t).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D :=
    integral_nonneg fun x => PParabolic.Equation.Internal.pFlux_monotone p _ _
  have hr : (∫ x, (g x t (u₁.interior t x) - g x t (u₂.interior t x)) *
      (u₁.interior t x - u₂.interior t x) ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤ 0 := by
    apply integral_nonpos_of_ae
    filter_upwards [hc] with x hx
    exact (PParabolic.Equation.Internal.Evolution.antitone_iff_product_nonpos _).1 hx.2.2 _ _
  linarith only [he, hflux, hr]


/-- The difference of the original value classes is the value class of the
 genuine V difference, on the common full-measure time set.
-/
private theorem IsEvolutionWitness.ae_value_difference
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {u₁ u₂ : PParabolic.FunctionSpaces.Evolution.HPath D b T}
    {z₁ z₂ : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    {d₁ d₂ : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (h₁ : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp g u₁ z₁ d₁)
    (h₂ : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp g u₂ z₂ d₂) :
    (fun t => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (z₁ t - z₂ t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T]
      (u₁ - u₂).interior := by
  filter_upwards [h₁.2.2.1, h₂.2.2.1] with t ht₁ ht₂
  rw [PParabolic.FunctionSpaces.DirichletSpace.toValueLp_sub, ht₁, ht₂]
  rfl


/-- The difference pairing is time integrable by genuine Bochner Hölder.
No separability of the whole dual is assumed.
-/
private theorem IsEvolutionWitness.integrable_difference_pairing
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {u₁ u₂ : PParabolic.FunctionSpaces.Evolution.HPath D b T}
    {z₁ z₂ : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    {d₁ d₂ : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (h₁ : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp g u₁ z₁ d₁)
    (h₂ : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp g u₂ z₂ d₂) :
    Integrable (fun t => (d₁ t - d₂ t) (z₁ t - z₂ t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
  PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p (h₁.2.1.sub h₂.2.1) (h₁.1.sub h₂.1)


/-- The original continuous H path supplies the raw energy lemma's H-infinity
 membership for the actual V difference, without a spatial pointwise bound.
-/
private theorem IsEvolutionWitness.memLp_value_difference
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {u₁ u₂ : PParabolic.FunctionSpaces.Evolution.HPath D b T}
    {z₁ z₂ : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    {d₁ d₂ : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (h₁ : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp g u₁ z₁ d₁)
    (h₂ : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp g u₂ z₂ d₂) :
    MemLp (fun t => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (z₁ t - z₂ t)) ∞ (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
  (memLp_congr_ae ((Wiener.Evolution.IsEvolutionWitness.ae_value_difference (h₁ := h₁) hp h₂))).2 ((u₁ - u₂).memLp_interior ∞)

/-- The original all-V compact-test identities give the raw difference identity
 with the genuine value map. No raw energy theorem is used here.
-/
theorem _root_.PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness.difference_weak_identity
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {u₁ u₂ : PParabolic.FunctionSpaces.Evolution.HPath D b T}
    {z₁ z₂ : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    {d₁ d₂ : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (h₁ : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp g u₁ z₁ d₁)
    (h₂ : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp g u₂ z₂ d₂) :
    ∀ (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
      (∫ t, inner ℝ (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (z₁ t - z₂ t))
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t, (d₁ t - d₂ t) v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  intro v φ hφ hc hs
  have hsub := h₁.2.2.2.1.sub hp h₂.2.2.2.1 h₁.2.1 h₂.2.1
  calc
    _ = ∫ t, inner ℝ ((u₁ - u₂).interior t)
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
      apply integral_congr_ae
      filter_upwards [(Wiener.Evolution.IsEvolutionWitness.ae_value_difference (h₁ := h₁) hp h₂)] with t ht
      rw [ht]
    _ = _ := hsub v φ hφ hc hs

end Wiener.Evolution
