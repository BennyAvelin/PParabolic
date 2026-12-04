/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.Equation.Evolution.Equation
public import PParabolic.GeneralReference.ReferenceDomain
import PParabolic.Equation.Evolution.MonotonicityPairings
import PParabolic.Obstacle.Penalty.ClippedPaths
import PParabolic.Analysis.PositivePartEnergy
import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletTruncation
import PParabolic.FunctionSpaces.TimeDependent.PositivePartTimeIdentity
import PParabolic.Obstacle.Penalty.ClippedExistence

/-! Monotonicity of clipped penalty paths with respect to their parameter. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped ENNReal

namespace PParabolic.Obstacle.Penalty

/-- The clipped reaction with penalty index `N` for obstacle `ψ`. -/
private def clippedRate {n : ℕ} {b T : ℝ}
    (ψ : PParabolic.Space n × ℝ → ℝ) (N : ℕ) :
    PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ :=
  fun x t s => ((N : ℕ) : ℝ) * max (ψ (x, (t : ℝ)) - max s 0) 0

/-- The source pairing has the required sign when both the state and index increase. -/
private theorem penalty_index_source_pairing_nonpos (N M : ℕ) (hNM : N ≤ M)
    (ψ s t : ℝ) :
    ((N : ℝ) * max (ψ - max s 0) 0 - (M : ℝ) * max (ψ - max t 0) 0) *
      max (s - t) 0 ≤ 0 := by
  by_cases hst : s ≤ t
  · rw [max_eq_right (sub_nonpos.mpr hst), mul_zero]
  · apply mul_nonpos_of_nonpos_of_nonneg _ (le_max_right _ _)
    apply sub_nonpos.mpr
    calc
      (N : ℝ) * max (ψ - max s 0) 0 ≤ (N : ℝ) * max (ψ - max t 0) 0 :=
        mul_le_mul_of_nonneg_left
          (max_le_max (sub_le_sub_left (max_le_max (le_of_not_ge hst) le_rfl) _) le_rfl)
          (Nat.cast_nonneg N)
      _ ≤ (M : ℝ) * max (ψ - max t 0) 0 :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hNM) (le_max_right _ _)

/-- Compare two solutions whose clipped penalty indices are ordered. -/
private theorem evolution_mono_index
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (b T : ℝ) (hbt : b < T) (N M : ℕ) (hNM : N ≤ M)
    (a : ℝ) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hgN : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction
      D.carrier b T ((N : ℝ) * a) (clippedRate ψ N))
    (hgM : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction
      D.carrier b T ((M : ℝ) * a) (clippedRate ψ M))
    (u₁ u₂ : PParabolic.FunctionSpaces.Evolution.HPath D.carrier b T)
    (hu₁ : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
      D.geometry.1 D.geometry.2.2.1 hp hbt 0 (clippedRate ψ N) u₁)
    (hu₂ : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
      D.geometry.1 D.geometry.2.2.1 hp hbt 0 (clippedRate ψ M) u₂) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier, u₁ t x ≤ u₂ t x := by
  have hk : 0 ≤ (0 : ℝ) := le_rfl
  have hinit₁ := hu₁.1
  have hinit₂ := hu₂.1
  obtain ⟨_, z₁, d₁, h₁⟩ := hu₁
  obtain ⟨_, z₂, d₂, h₂⟩ := hu₂
  obtain ⟨c, w, hc, hw, hfull⟩ :=
    PParabolic.FunctionSpaces.DirichletSpace.exists_positivePart_memLp
      (fun t => z₁ t - z₂ t) (h₁.1.sub h₂.1) hk
  have hshared :
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
            (u := w t) hp =
          Lp.posPart ((u₁ - u₂).interior t - c) := by
    filter_upwards [h₁.2.2.1, h₂.2.2.1] with t ht₁ ht₂
    change PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
        (u := w t) hp =
      Lp.posPart ((u₁.interior t - u₂.interior t) - c)
    rw [← ht₁, ← ht₂, ← PParabolic.FunctionSpaces.DirichletSpace.toValueLp_sub]
    exact ((hfull t).2.2.2 hp).1
  have hpair :
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (d₁ t - d₂ t) (w t) ≤ 0 := by
    filter_upwards [h₁.2.2.1, h₂.2.2.1, h₁.2.2.2.2, h₂.2.2.2.2,
      (PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction.Internal.ae_time_reaction_memLp
        (hg := hgN) u₁ z₁ h₁.1),
      (PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction.Internal.ae_time_reaction_memLp
        (hg := hgM) u₂ z₂ h₂.1)] with t ht₁ ht₂ he₁ he₂ hr₁ hr₂
    have hJ :
        PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
            (u := z₁ t - z₂ t) hp = u₁.interior t - u₂.interior t := by
      rw [PParabolic.FunctionSpaces.DirichletSpace.toValueLp_sub, ht₁, ht₂]
    have hsv :
        ((z₁ t - z₂ t).scalarLp : PParabolic.Space n → ℝ) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure D.carrier]
          fun x => u₁.interior t x - u₂.interior t x := by
      filter_upwards [(z₁ t - z₂ t).toValueLp_ae hp,
        Lp.coeFn_sub (u₁.interior t) (u₂.interior t)] with x hx hy
      rw [hJ] at hx
      exact hx.symm.trans hy
    have hv :
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
            (u := w t) hp : PParabolic.Space n → ℝ) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure D.carrier]
          fun x => max (u₁.interior t x - u₂.interior t x - (0 : ℝ)) 0 := by
      filter_upwards [(w t).toValueLp_ae hp, (hfull t).1, hsv] with x hx hy hz
      rw [hx, hy, hz]
    have hG :
        ((w t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure D.carrier]
          fun x => if (0 : ℝ) < u₁.interior t x - u₂.interior t x then
            (z₁ t).gradientLp x - (z₂ t).gradientLp x else 0 := by
      filter_upwards [(hfull t).2.1, hsv,
        Lp.coeFn_sub (z₁ t).gradientLp (z₂ t).gradientLp] with x hx hy hz
      rw [hx]
      change (if (0 : ℝ) < (z₁ t - z₂ t).scalarLp x then
        (z₁ t - z₂ t).gradientLp x else 0) = _
      rw [hy, PParabolic.FunctionSpaces.DirichletSpace.gradientLp_sub, hz]
      rfl
    have hload :
        (∫ x, clippedRate ψ N x t (u₁.interior t x) *
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
            (u := w t) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier) -
        (∫ x, clippedRate ψ M x t (u₂.interior t x) *
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
            (u := w t) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier) ≤ 0 := by
      have hi₁ : Integrable (fun x => clippedRate ψ N x t (u₁.interior t x) *
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
            (u := w t) hp) x) (PParabolic.FunctionSpaces.spatialMeasure D.carrier) :=
        hr₁.integrable_mul (Lp.memLp
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
            (u := w t) hp))
      have hi₂ : Integrable (fun x => clippedRate ψ M x t (u₂.interior t x) *
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
            (u := w t) hp) x) (PParabolic.FunctionSpaces.spatialMeasure D.carrier) :=
        hr₂.integrable_mul (Lp.memLp
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
            (u := w t) hp))
      rw [← integral_sub hi₁ hi₂]
      apply integral_nonpos_of_ae
      filter_upwards [hv] with x hx
      rw [← sub_mul, hx]
      simpa only [clippedRate, sub_zero, Pi.zero_apply] using
        penalty_index_source_pairing_nonpos N M hNM
          (ψ (x, (t : ℝ))) (u₁.interior t x) (u₂.interior t x)
    have hflux :
        0 ≤ (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z₁ t).gradientLp x))
            ((w t).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier) -
          (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z₂ t).gradientLp x))
            ((w t).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier) := by
      rw [← integral_sub
        (PParabolic.Equation.Internal.integrable_pFlux_inner p
          (Lp.memLp (z₁ t).gradientLp) (Lp.memLp (w t).gradientLp))
        (PParabolic.Equation.Internal.integrable_pFlux_inner p
          (Lp.memLp (z₂ t).gradientLp) (Lp.memLp (w t).gradientLp))]
      apply integral_nonneg_of_ae
      filter_upwards [hG] with x hx
      rw [← inner_sub_left, hx]
      split_ifs
      · exact PParabolic.Equation.Internal.pFlux_monotone p _ _
      · simp only [inner_zero_right, Pi.zero_apply]
        exact le_rfl
    have he₁w := he₁ (w t)
    have he₂w := he₂ (w t)
    change d₁ t (w t) - d₂ t (w t) ≤ 0
    linarith only [he₁w, he₂w, hload, hflux]
  obtain ⟨_, hE⟩ :=
    PParabolic.FunctionSpaces.Internal.Evolution.positivePartEnergy_time_identity
      hp hbt (u₁ - u₂) c (h₁.2.1.sub h₂.2.1) hw
      (h₁.2.2.2.1.sub hp h₂.2.2.2.1 h₁.2.1 h₂.2.1) hshared
  have hinit : (u₁ - u₂) (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = 0 := by
    change u₁ (PParabolic.FunctionSpaces.Evolution.initialTime hbt) -
      u₂ (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = 0
    rw [hinit₁, hinit₂, sub_self]
  have hzE : PParabolic.Analysis.Internal.Analysis.positivePartEnergy
      (0 : PParabolic.FunctionSpaces.ValueLp D.carrier) c = 0 := by
    apply (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_eq_zero_iff _ _).mpr
    filter_upwards [Lp.coeFn_zero ℝ 2
      (PParabolic.FunctionSpaces.spatialMeasure D.carrier), hc] with x hx hy
    change (0 : PParabolic.FunctionSpaces.ValueLp D.carrier) x = 0 at hx
    rw [hx, hy]
  intro t
  have hEt := hE (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t t.property.1
  rw [hinit, hzE, sub_zero] at hEt
  have hI :
      (∫ τ, (d₁ τ - d₂ τ) (w τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
        (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t) ≤ 0 :=
    integral_nonpos_of_ae (hpair.filter_mono (ae_mono Measure.restrict_le_self))
  have he0 := le_antisymm (hEt.trans_le hI)
    (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_nonneg ((u₁ - u₂) t) c)
  have horder :=
    (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_eq_zero_iff _ _).mp he0
  filter_upwards [horder, Lp.coeFn_sub (u₁ t) (u₂ t), hc] with x hx hy hz
  change (u₁ t - u₂ t) x ≤ c x at hx
  rw [hy, hz] at hx
  change u₁ t x - u₂ t x ≤ (0 : ℝ) at hx
  linarith only [hx]

/-- (manuscript, `subsec:penalization`): choose the unique clipped penalty path at every index and
finite horizon, and compare the same selected paths by a zero-trace positive-part energy test.
The obstacle is only required to be bounded and measurable. -/
theorem penalty_paths_mono_parameter {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpW : PParabolic.IsWienerExponent n p)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b a : ℝ) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψm : Measurable ψ)
    (hψbounds : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (hψcompact : HasCompactSupport ψ)
    (hψsupport : tsupport ψ ⊆ D.carrier ×ˢ Set.Ioi b) :
    ∃ hpE : PParabolic.IsEnergyExponent n p,
      ∀ (T : ℝ) (hT : b < T),
        ∃ (u : ℕ → PParabolic.FunctionSpaces.Evolution.HPath D.carrier b T),
          (∀ j,
            PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
              D.geometry.1 D.geometry.2.2.1 hpE hT 0
              (fun x t s => ((j + 1 : ℕ) : ℝ) *
                max (ψ (x, (t : ℝ)) - max s 0) 0) (u j) ∧
            ∃ (z : PParabolic.FunctionSpaces.Evolution.Time b T →
                  PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1)
              (d : PParabolic.FunctionSpaces.Evolution.Time b T →
                  PParabolic.FunctionSpaces.Evolution.DirichletDual hn p
                    D.geometry.1 D.geometry.2.2.1)
              (U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
              (G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T →
                PParabolic.HilbertVec n),
              PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p
                D.geometry.1 D.geometry.2.2.1 hpE
                (fun x t s => ((j + 1 : ℕ) : ℝ) *
                  max (ψ (x, (t : ℝ)) - max s 0) 0) (u j) z d ∧
              PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p
                D.geometry.1 D.geometry.2.2.1 (u j) z U G ∧
              PParabolic.FunctionSpaces.Evolution.HasEnergyIdentity p
                (fun x t s => ((j + 1 : ℕ) : ℝ) *
                  max (ψ (x, (t : ℝ)) - max s 0) 0) (u j) U G) ∧
          (∀ (v : ℕ → PParabolic.FunctionSpaces.Evolution.HPath D.carrier b T),
            (∀ j,
              PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
                D.geometry.1 D.geometry.2.2.1 hpE hT 0
                (fun x t s => ((j + 1 : ℕ) : ℝ) *
                  max (ψ (x, (t : ℝ)) - max s 0) 0) (v j) ∧
              ∃ (z : PParabolic.FunctionSpaces.Evolution.Time b T →
                    PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1)
                (d : PParabolic.FunctionSpaces.Evolution.Time b T →
                    PParabolic.FunctionSpaces.Evolution.DirichletDual hn p
                      D.geometry.1 D.geometry.2.2.1)
                (U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
                (G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T →
                  PParabolic.HilbertVec n),
                PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p
                  D.geometry.1 D.geometry.2.2.1 hpE
                  (fun x t s => ((j + 1 : ℕ) : ℝ) *
                    max (ψ (x, (t : ℝ)) - max s 0) 0) (v j) z d ∧
                PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p
                  D.geometry.1 D.geometry.2.2.1 (v j) z U G ∧
                PParabolic.FunctionSpaces.Evolution.HasEnergyIdentity p
                  (fun x t s => ((j + 1 : ℕ) : ℝ) *
                    max (ψ (x, (t : ℝ)) - max s 0) 0) (v j) U G) →
            v = u) ∧
          (∀ j (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T),
            ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
              u j t x ≤ u (j + 1) t x) := by
  obtain ⟨hpLower, _⟩ := PParabolic.IsWienerExponent.singular_threshold_and_energy
    hn p hpW
  obtain ⟨hpE, hpaths⟩ := _root_.PParabolic.Obstacle.Penalty.exists_clipped_penalty_paths
    hn p hpW D b a ha ψ hψm hψbounds hψcompact hψsupport
  have hψTmeas (T : ℝ) (hT : b < T) :
      Measurable (fun y : PParabolic.Space n ×
        PParabolic.FunctionSpaces.Evolution.Time b T => ψ (y.1, (y.2 : ℝ))) := by
    apply hψm.comp
    exact measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd)
  have hψTnull (T : ℝ) (hT : b < T) :
      NullMeasurable (fun y : PParabolic.Space n ×
        PParabolic.FunctionSpaces.Evolution.Time b T => ψ (y.1, (y.2 : ℝ)))
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T) :=
    (hψTmeas T hT).nullMeasurable
  have hψTb (T : ℝ) (hT : b < T) :
      ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T,
        0 ≤ ψ (y.1, (y.2 : ℝ)) ∧ ψ (y.1, (y.2 : ℝ)) ≤ a :=
    Filter.Eventually.of_forall fun y => hψbounds (y.1, (y.2 : ℝ))
  have hreaction (T : ℝ) (hT : b < T) (N : ℕ) :
      PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D.carrier b T
        ((N : ℝ) * a) (clippedRate ψ N) := by
    have hclip := PParabolic.Obstacle.Internal.Evolution.exists_unique_clipped_penalty
      n hn p hpLower D.carrier D.geometry.1 D.geometry.2.2.1 D.geometry.2.2.2
      b T hT (N : ℝ) a (Nat.cast_nonneg N) ha
      (fun x t => ψ (x, (t : ℝ))) (hψTnull T hT) (hψTb T hT)
    have hreaction' :
        PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D.carrier b T
          ((N : ℝ) * a) (clippedRate ψ N) := by
      change PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction
        D.carrier b T ((N : ℝ) * a)
        (fun x t s => (N : ℝ) * max (ψ (x, (t : ℝ)) - max s 0) 0)
      exact hclip.1
    exact hreaction'
  refine ⟨hpE, ?_⟩
  intro T hT
  have hpathsT (j : ℕ) := hpaths j T hT
  choose u hu huniq using hpathsT
  have horder (j : ℕ) :
      ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
          u j t x ≤ u (j + 1) t x := by
    have hsol₁ := (hu j).1
    have hsol₂ := (hu (j + 1)).1
    have hg₁ := hreaction T hT (j + 1)
    have hg₂ := hreaction T hT (j + 2)
    simpa only [clippedRate] using
      evolution_mono_index hn p D hpE b T hT (j + 1) (j + 2) (by omega)
        a ψ hg₁ hg₂ (u j) (u (j + 1)) hsol₁ hsol₂
  have hfamily_unique :
      ∀ (v : ℕ → PParabolic.FunctionSpaces.Evolution.HPath D.carrier b T),
        (∀ j,
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
            D.geometry.1 D.geometry.2.2.1 hpE hT 0
            (fun x t s => ((j + 1 : ℕ) : ℝ) *
              max (ψ (x, (t : ℝ)) - max s 0) 0) (v j) ∧
          ∃ (z : PParabolic.FunctionSpaces.Evolution.Time b T →
                PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1)
            (d : PParabolic.FunctionSpaces.Evolution.Time b T →
                PParabolic.FunctionSpaces.Evolution.DirichletDual hn p
                  D.geometry.1 D.geometry.2.2.1)
            (U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
            (G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T →
              PParabolic.HilbertVec n),
            PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p
              D.geometry.1 D.geometry.2.2.1 hpE
              (fun x t s => ((j + 1 : ℕ) : ℝ) *
                max (ψ (x, (t : ℝ)) - max s 0) 0) (v j) z d ∧
            PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p
              D.geometry.1 D.geometry.2.2.1 (v j) z U G ∧
            PParabolic.FunctionSpaces.Evolution.HasEnergyIdentity p
              (fun x t s => ((j + 1 : ℕ) : ℝ) *
                max (ψ (x, (t : ℝ)) - max s 0) 0) (v j) U G) →
        v = u := by
    intro v hv
    funext j
    exact huniq j (v j) (hv j)
  exact ⟨u, hu, hfamily_unique, horder⟩

end PParabolic.Obstacle.Penalty
