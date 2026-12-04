/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.Rothe.Variational.EulerLinearizedLimits
public import PParabolic.Existence.Rothe.Variational.EulerProductEnergy
public import PParabolic.Existence.Rothe.Variational.EulerTerminalWeakLimit
public import PParabolic.Existence.Reaction.LinearizedEnergyIdentity
public import PParabolic.Existence.Reaction.JointEnergyIdentity
public import PParabolic.Analysis.EnergyDiagonal
public import PParabolic.Equation.Operator.MintyIdentification
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution


/-! Original-data nonlinear evolution and physical energy from one Euler family.
The terminal weak-H lower bound and the pre-Minty linearized energy identity
supply the physical diagonal internally. Clipped comparison is separate.
-/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace Wiener.Evolution
variable {n : ℕ} {D : Set (PParabolic.Space n)}

/-- Arbitrary original H data produce a nonlinear solution, its actual raw
witness, and the original closed-time energy on the same joint fields. -/
theorem _root_.PParabolic.Existence.Internal.Evolution.exists_euler_minty_evolution
    (hn : 2 ≤ n) (ho : IsOpen D) (hb : Bornology.IsBounded D) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (hDboundary : PParabolic.Analysis.HasLipschitzBoundary D) (b T : ℝ) (hbt : b < T)
    (q₀ : PParabolic.FunctionSpaces.ValueLp D) (M : ℝ) (g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ)
    (hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T M g) :
    ∃ (W : PParabolic.FunctionSpaces.Evolution.HPath D b T) (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
      (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
      (U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n),
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hbt q₀ g W ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp g W z d ∧
      PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p ho hb W z U G ∧
      MemLp U 2 (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
      MemLp G p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧ PParabolic.FunctionSpaces.Evolution.HasEnergyIdentity p g W U G := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    inferInstanceAs (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
  obtain ⟨AF, AR, hAF, hAR, C₁, C, Cδ, Binit, hproducerTail1⟩ :=
    PParabolic.Existence.Internal.Evolution.exists_euler_common_linearized_limits hn ho hb p hp hDboundary b T hbt q₀ M g hg
  obtain ⟨hC₁, hC, hCδ, hBinit, v₀, u, w, d, hproducerTail2⟩ := hproducerTail1
  obtain ⟨hfamily, A, B, K, hA, hB, hK, hlimits⟩ := hproducerTail2
  dsimp only at hlimits
  obtain ⟨hinit, hweighted, hchain, hstep, haction, hcanonical, hdist, hJhat, hlimitsTail1⟩ := hlimits
  obtain ⟨hVhat, hD, hbound, ht, hgap, U, σ, hσ, hlimitsTail2⟩ := hlimitsTail1
  obtain ⟨hhat, hbar, hUbound, z, hJz, hJae, hweak, hU2, hlimitsTail3⟩ := hlimitsTail2
  obtain ⟨hhat2, hbar2, G, hGsec, hGstep, hgrad, F, hF, hlimitsTail4⟩ := hlimitsTail3
  obtain ⟨Ujoint, hUjoint, hUscalar, hHjoint, hscalar, hscalarlim, hmeasure, hRm, hlimitsTail5⟩ := hlimitsTail4
  obtain ⟨hR, hRs, hRlim, hRclasses, hRsame, hfinite, hRdual, hRfinite, hlimitsTail6⟩ := hlimitsTail5
  obtain ⟨hd, dlimit, W, hdlimit, hdae, hdclass, hcanonicalClass, hdweak, hlimitsTail7⟩ := hlimitsTail6
  obtain ⟨hWclass, hshared, hinitial, hWbound, hWsq, hdlimitMem, hpair, hderiv, hlimitsTail8⟩ := hlimitsTail7
  obtain ⟨hrawenergy, hrep, hPDE⟩ := hlimitsTail8
  have hlinear : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      dlimit t v + (∫ x, inner ℝ (F (x,t)) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        ∫ x, g x t (W.interior t x) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D :=
    hPDE.mono fun t ht v => (ht v).2.2
  have hdual : ∀ L : StrongDual ℝ (Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)), Tendsto (fun j => L (PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivativeTimeLp hp hbt
        (Nat.succ_pos (σ j)) (u (σ j)))) atTop
        (𝓝 (L (hdlimitMem.toLp (fun t => dlimit t)))) := by
    intro L
    simpa only [hcanonicalClass, Lp.toLp_coeFn] using hdweak L
  dsimp only at hfamily
  obtain ⟨hfpos, hfmesh, hfinit, hfweighted, hfinitialBound, hfinitialBudget,
    hfchain, hfstep, hfaction, hfpde, hfvalue, hfaffine, hftrace, hftraceLim,
    hfdist, hfmem, hfdBound, hfknots, hfbar, hfclosed, hfrest⟩ := hfamily
  let E := (‖q₀‖ + 1) ^ 2 + C * (T - b) * |M| ^ p.conjugate
  have hterminalBound (j : ℕ) : ‖u (σ j) (Fin.last (σ j + 1))‖ ≤ Real.sqrt E :=
    Real.le_sqrt_of_sq_le (hfknots (σ j) (Fin.last (σ j + 1)))
  have hstrong : Tendsto (fun j => PParabolic.FunctionSpaces.Internal.Evolution.closedPathTimeLp p
      (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt (Nat.succ_pos (σ j)) (u (σ j)))) atTop
      (𝓝 (PParabolic.FunctionSpaces.Internal.Evolution.closedPathTimeLp p W)) := by
    rw [hWclass]
    exact hhat
  obtain ⟨hterminalScalar, hterminalWeak, hterminal⟩ :=
    PParabolic.Existence.Internal.Evolution.terminal_weak_and_norm_sq_le_of_affine_limits hp hbt
      (fun j => σ j + 1) (fun j => Nat.succ_pos (σ j)) (fun j => u (σ j))
      W hdlimitMem hderiv hstrong hdual (Real.sqrt E) hterminalBound
  have hinitialKnots : Tendsto (fun j => u (σ j) 0) atTop (𝓝 q₀) :=
    (hinit.comp hσ.tendsto_atTop).congr (fun j => (hchain (σ j)).1.symm)
  have hfiniteEnergy (j : ℕ) :
      ‖u (σ j) (Fin.last (σ j + 1))‖ ^ 2 / 2 +
        (∫ y, ‖PParabolic.Existence.Internal.Evolution.dirichletGradientStepProductProfile hbt (Nat.succ_pos (σ j))
          (w (σ j)) y‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≤
      ‖u (σ j) 0‖ ^ 2 / 2 +
        ∫ y, PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt (Nat.succ_pos (σ j)) g
          (u (σ j)) y * PParabolic.Existence.Internal.Evolution.eulerHStepProductProfile hbt (Nat.succ_pos (σ j))
            (u (σ j)) y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T :=
    PParabolic.Existence.Internal.Evolution.finite_euler_product_energy_le hp hbt (Nat.succ_pos (σ j)) (u (σ j))
      (w (σ j)) (PParabolic.Existence.Internal.Evolution.uniformCellReaction hbt (Nat.succ_pos (σ j)) g)
      (fun k => (PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction.Internal.uniformCellReaction (hg := hg) hbt (Nat.succ_pos (σ j)) k))
      (fun k => (hstep (σ j) k).1) (fun k => (hstep (σ j) k).2)
  have hwork : Tendsto (fun j => ∫ y,
      PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt (Nat.succ_pos (σ j)) g (u (σ j)) y *
        PParabolic.Existence.Internal.Evolution.eulerHStepProductProfile hbt (Nat.succ_pos (σ j)) (u (σ j)) y
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) atTop
      (𝓝 (∫ y, g y.1 y.2 (Ujoint y) * Ujoint y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)) := by
    apply PParabolic.Analysis.Internal.EnergyDiagonal.tendsto_integral_mul_of_toLp
      (fun j => hRs (σ j) 2)
      (fun j => PParabolic.Existence.Internal.Evolution.memLp_eulerHStepProductProfile (hb := hb) hbt (Nat.succ_pos (σ j))
        (u (σ j))) (hR 2) (Lp.memLp Ujoint)
    · apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ _ _ _).mpr
      simpa only [ENNReal.ofReal_ofNat, Pi.sub_apply] using! hRlim 2 (by norm_num)
    · simpa only [Lp.toLp_coeFn] using hHjoint
  obtain ⟨hpair', hfluxInt, hworkInt, hfluxTime, hworkTime, henergy⟩ :=
    PParabolic.Existence.Internal.Evolution.linearized_energy_identity hp hbt hg (Lp.memLp z) hdlimitMem hshared hderiv
      hrep (Lp.memLp Ujoint) (Lp.memLp (G z)) (Lp.memLp F) hlinear
  have hfull : PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) =
      PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    have hslice : PParabolic.FunctionSpaces.Internal.Evolution.timeSlice (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) = univ := by
      ext t
      exact iff_of_true ⟨t.property.1, t.property.2.le⟩ (mem_univ t)
    simp only [PParabolic.FunctionSpaces.Evolution.timeSliceMeasure, hslice, Measure.restrict_univ]
  have hlimitEnergy : ‖W (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)‖ ^ 2 / 2 +
      (∫ y, inner ℝ (F y) (G z y) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) =
      ‖q₀‖ ^ 2 / 2 +
        ∫ y, g y.1 y.2 (Ujoint y) * Ujoint y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
    have he := henergy (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) hbt.le
    rw [hfull, hinitial] at he
    have hf : (∫ y, inner ℝ (F y) (G z y) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) =
        ∫ t, ∫ x, inner ℝ (F (x,t)) (G z (x,t))
          ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
      simpa only [PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure] using! (integral_prod_symm _ hfluxInt)
    have hr : (∫ y, g y.1 y.2 (Ujoint y) * Ujoint y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) =
        ∫ t, ∫ x, g x t (Ujoint (x,t)) * Ujoint (x,t)
          ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
      simpa only [PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure] using! (integral_prod_symm _ hworkInt)
    exact (congrArg (fun a => ‖W (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)‖ ^ 2 / 2 + a) hf).trans
      (he.trans (congrArg (fun a => ‖q₀‖ ^ 2 / 2 + a) hr.symm))
  have hlower : ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop,
      ‖W (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)‖ ^ 2 / 2 ≤
        ‖u (σ j) (Fin.last (σ j + 1))‖ ^ 2 / 2 + δ := by
    intro δ hδ
    filter_upwards [hterminal (2 * δ) (by linarith only [hδ])] with j hj
    linarith only [hj]
  have hphysicalDiagonal := PParabolic.Analysis.Internal.EnergyDiagonal.eventually_energy_le_of_limit_identity
    hfiniteEnergy ((hinitialKnots.norm.pow 2).div_const 2) hwork hlower hlimitEnergy
  let gradients := fun j =>
    (PParabolic.Existence.Internal.Evolution.memLp_dirichletGradientStepProductProfile hbt (Nat.succ_pos (σ j))
      (w (σ j))).toLp
      (PParabolic.Existence.Internal.Evolution.dirichletGradientStepProductProfile hbt (Nat.succ_pos (σ j)) (w (σ j)))
  have hfluxClass (j : ℕ) : PParabolic.Equation.Internal.pFluxLp p (gradients j) =
      (PParabolic.Existence.Internal.Evolution.memLp_dirichletFluxStepProductProfile hbt (Nat.succ_pos (σ j))
        (w (σ j))).toLp
        (PParabolic.Existence.Internal.Evolution.dirichletFluxStepProductProfile hbt (Nat.succ_pos (σ j)) (w (σ j))) := by
    apply Lp.ext
    filter_upwards [PParabolic.Equation.Internal.coeFn_pFluxLp p (gradients j),
      (PParabolic.Existence.Internal.Evolution.memLp_dirichletGradientStepProductProfile hbt (Nat.succ_pos (σ j))
        (w (σ j))).coeFn_toLp,
      (PParabolic.Existence.Internal.Evolution.memLp_dirichletFluxStepProductProfile hbt (Nat.succ_pos (σ j))
        (w (σ j))).coeFn_toLp] with y hflux hgradient hphysical
    rw [hflux, hphysical]
    exact congrArg (PParabolic.Equation.pFlux p) hgradient
  have hfluxWeak : ∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)),
      Tendsto (fun j => L (PParabolic.Equation.Internal.pFluxLp p (gradients j))) atTop (𝓝 (L F)) := by
    intro L
    simpa only [hfluxClass] using! hF L
  have hpairEnergy (j : ℕ) :
      (∫ y, inner ℝ (PParabolic.Equation.pFlux p (gradients j y)) (gradients j y)
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) =
      ∫ y, ‖PParabolic.Existence.Internal.Evolution.dirichletGradientStepProductProfile hbt (Nat.succ_pos (σ j))
        (w (σ j)) y‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
    apply integral_congr_ae
    filter_upwards [(PParabolic.Existence.Internal.Evolution.memLp_dirichletGradientStepProductProfile hbt
      (Nat.succ_pos (σ j)) (w (σ j))).coeFn_toLp] with y hy
    rw [PParabolic.Existence.Internal.inner_pFlux_self, hy]
  have hdiagonal : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      (∫ y, inner ℝ (PParabolic.Equation.pFlux p (gradients j y)) (gradients j y)
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≤
      (∫ y, inner ℝ (F y) (G z y) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) + ε := by
    intro ε hε
    simpa only [hpairEnergy] using hphysicalDiagonal ε hε
  have hidentified := (PParabolic.Equation.Internal.minty_identification p gradients (G z) F hgrad hfluxWeak hdiagonal).2
  have hsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      F (x,t) = PParabolic.Equation.pFlux p (G z (x,t)) :=
    PParabolic.Existence.Internal.Evolution.ae_spatial_sections_of_ae_spaceTime hidentified
  have hequation : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      dlimit t v + (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z t).gradientLp x))
        (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
          ∫ x, g x t (W.interior t x) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    filter_upwards [hsections, hrep.2.2, hlinear] with t hFt hGt he
    intro v
    have hflux : (∫ x, inner ℝ (F (x,t)) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z t).gradientLp x)) (v.gradientLp x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      apply integral_congr_ae
      filter_upwards [hFt, hGt.2] with x hFx hGx
      rw [hFx, hGx]
    rw [← hflux]
    exact he v
  have hwitness : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp g W (fun t => z t)
      (fun t => dlimit t) := ⟨Lp.memLp z, hdlimitMem, hshared, hderiv, hequation⟩
  exact ⟨W, (fun t => z t), (fun t => dlimit t), (fun y => Ujoint y), (fun y => G z y),
    ⟨hinitial, (fun t => z t), (fun t => dlimit t), hwitness⟩, hwitness, hrep,
    Lp.memLp Ujoint, Lp.memLp (G z),
    hwitness.has_energy_identity hp hbt hg hrep (Lp.memLp Ujoint) (Lp.memLp (G z))⟩

end Wiener.Evolution
end
