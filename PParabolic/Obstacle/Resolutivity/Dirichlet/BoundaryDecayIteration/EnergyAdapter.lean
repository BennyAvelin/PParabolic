/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Resolutivity.Dirichlet.OrderedLiftComparison.EnergySolution
public import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.LocalCylinder
public import PParabolic.Equation.Weak.OpenDomain
import PParabolic.Equation.Weak.Basic.Adapters
import PParabolic.Obstacle.Resolutivity.Dirichlet.BarrierSandwich.NeighborhoodGraphEnergy
import PParabolic.Dirichlet.BoxUnion.BarrierSandwich.LiftBound
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
open Set Filter MeasureTheory Wiener Wiener.Evolution Wiener.Replacement Wiener.LocalEnergy.Weak
open scoped Topology ENNReal ContDiff

private theorem dd34_energy_time_adapter {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a H : ℝ} (hH : 0 < H)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a (a + H))
    (S : PParabolic.BoxUnionEnergySolution p hD hDb hH F) :
    ∃ w : ℝ → PParabolic.MixedGraph p hD,
      MemLp w p.q (volume.restrict (Ioo a (a + H))) ∧
      (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a + H) =>
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t.val)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)] S.path.interior ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H), w t.val = S.correction t) ∧
      ∃ d : ℝ → StrongDual ℝ (PParabolic.MixedGraph p hD),
        MemLp d p.dual.q (volume.restrict (Ioo a (a + H))) ∧
        (∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
          ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
          tsupport φ ⊆ Ioo a (a + H) →
          (∫ t in Ioo a (a + H),
            inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t))
              (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t) =
            -(∫ t in Ioo a (a + H), d t v * φ t)) := by
  let timeEmbedding : PParabolic.FunctionSpaces.Evolution.Time a (a + H) ↪ ℝ :=
    ⟨Subtype.val, Subtype.val_injective⟩
  let w : ℝ → PParabolic.MixedGraph p hD :=
    Function.extend timeEmbedding S.correction (fun _ => 0)
  have hwInside (t : PParabolic.FunctionSpaces.Evolution.Time a (a + H)) : w t.val = S.correction t :=
    timeEmbedding.injective.extend_apply S.correction (fun _ => 0) t
  have hwTime : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a + H) => w t.val) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) := by
    convert S.correctionMemLp using 1
    funext t
    exact hwInside t
  have hw : MemLp w p.q (volume.restrict (Ioo a (a + H))) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff
      (b := a) (T := a + H) (f := w)).mp hwTime
  have hUrep :
      (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a + H) => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t.val)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)] S.path.interior := by
    filter_upwards [S.pathRep] with t ht
    rw [hwInside t]
    exact ht
  let d : ℝ → StrongDual ℝ (PParabolic.MixedGraph p hD) :=
    Function.extend timeEmbedding S.derivative (fun _ => 0)
  have hdInside (t : PParabolic.FunctionSpaces.Evolution.Time a (a + H)) : d t.val = S.derivative t :=
    timeEmbedding.injective.extend_apply S.derivative (fun _ => 0) t
  have hdTime : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a + H) => d t.val) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) := by
    convert S.derivativeMemLp using 1
    funext t
    exact hdInside t
  have hd : MemLp d p.dual.q (volume.restrict (Ioo a (a + H))) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff
      (b := a) (T := a + H) (f := d)).mp hdTime
  have hderiv : ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a (a + H) →
      (∫ t in Ioo a (a + H),
        inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t) =
        -(∫ t in Ioo a (a + H), d t v * φ t) := by
    intro v φ hφ hcompact hsupport
    calc
      (∫ t in Ioo a (a + H),
          inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t) =
          ∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H),
            inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t.val))
              (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val
              ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H) :=
        (PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp (b := a) (T := a + H) _).symm
      _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H),
            inner ℝ (S.path.interior t) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) *
              deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H) := by
        apply integral_congr_ae
        filter_upwards [hUrep] with t ht
        exact congrArg
          (fun z : PParabolic.FunctionSpaces.ValueLp D => inner ℝ z (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val)
          ht
      _ = -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H),
            S.derivative t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) :=
        S.pathDerivative.test v φ hφ hcompact hsupport
      _ = -(∫ t in Ioo a (a + H), d t v * φ t) := by
        have hright :
            (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H), S.derivative t v * φ t.val
                ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) =
              ∫ t in Ioo a (a + H), d t v * φ t := by
          calc
            (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H), S.derivative t v * φ t.val
                ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) =
                ∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H), d t.val v * φ t.val
                  ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H) := by
              apply integral_congr_ae
              exact Filter.Eventually.of_forall fun t =>
                congrArg (fun d' : StrongDual ℝ (PParabolic.MixedGraph p hD) =>
                  d' v * φ t.val) (hdInside t).symm
            _ = ∫ t in Ioo a (a + H), d t v * φ t :=
              PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp (b := a) (T := a + H)
                (fun t : ℝ => d t v * φ t)
        rw [hright]
  exact ⟨w, hw, hUrep, hwInside, d, hd, hderiv⟩

private theorem dd34_energy_space_adapter {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a H : ℝ} (hH : 0 < H) (F : PParabolic.Existence.Replacement.SmoothLifting D a (a + H))
    (S : PParabolic.BoxUnionEnergySolution p hD hDb hH F)
    (w : ℝ → PParabolic.MixedGraph p hD)
    (hwInside : ∀ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H), w t.val = S.correction t) :
    ∃ uraw rep : PParabolic.Space n × ℝ → ℝ, ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a (a + H) uraw G ∧
      PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p
        (PParabolic.spaceTimeCylinder D a (a + H)) uraw ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.spaceTimeCylinder D a (a + H)) uraw G ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D a (a + H)),
        (∫ z in PParabolic.spaceTimeCylinder D a (a + H), PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p uraw G φ z) = 0) ∧
      (∀ᵐ t ∂volume.restrict (Ioo a (a + H)), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        rep (x,t) = PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t) x) ∧
      (∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
          (PParabolic.spaceTimeCylinder D a (a + H)),
        uraw z = F.toFun z + rep z) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H),
        (fun x => uraw (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => S.path.interior t x + F.toFun (x,t.val)) ∧
        (fun x => G (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p F S.correction t) := by
  obtain ⟨uraw, G, henergy, hsolution, hG, hshare⟩ :=
    PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd2_energy_lift_isWeakSolutionOn p hD hDb hH F S
  let rep : PParabolic.Space n × ℝ → ℝ := fun z => uraw z - F.toFun z
  have hboch : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p
      (PParabolic.spaceTimeCylinder D a (a + H)) uraw := hsolution.1
  obtain ⟨G', hG', hweak'⟩ := hsolution.2
  have hopen : IsOpen (PParabolic.spaceTimeCylinder D a (a + H)) := hD.prod isOpen_Ioo
  obtain ⟨_, _, _, _, huniq⟩ :=
    PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p hopen uraw hboch
  have hweak : ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D a (a + H)),
      (∫ z in PParabolic.spaceTimeCylinder D a (a + H), PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p uraw G φ z) = 0 := by
    intro φ
    have heqG := (huniq G hG.1 hG.2).2 φ.val
      φ.property.1 φ.property.2.1 φ.property.2.2
    have heqG' := (huniq G' hG'.1 hG'.2).2 φ.val
      φ.property.1 φ.property.2.1 φ.property.2.2
    calc
      (∫ z in PParabolic.spaceTimeCylinder D a (a + H), PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p uraw G φ.val z) =
          ∫ z in PParabolic.spaceTimeCylinder D a (a + H), PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p uraw G' φ.val z :=
        heqG.2.2.symm.trans heqG'.2.2
      _ = 0 := hweak' φ
  have hrepSub : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      rep (x,t.val) = PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (S.correction t) x := by
    filter_upwards [hshare, S.pathRep] with t ht hpath
    have hpath' := Lp.ext_iff.mp hpath
    filter_upwards [ht.1, hpath'] with x hu hux
    calc
      rep (x,t.val) = uraw (x,t.val) - F.toFun (x,t.val) := rfl
      _ = (S.path.interior t x + F.toFun (x,t.val)) -
            F.toFun (x,t.val) := by rw [hu]
      _ = PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (S.correction t) x := by
        rw [← hux]
        ring
  have hrep : ∀ᵐ t ∂volume.restrict (Ioo a (a + H)), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      rep (x,t) = PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t) x := by
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff
      (b := a) (T := a + H)
      (P := fun t => ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        rep (x,t) = PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t) x)).mp
    filter_upwards [hrepSub] with t ht
    filter_upwards [ht] with x hx
    exact hx.trans (congrArg
      (fun w' : PParabolic.MixedGraph p hD => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD w' x)
      (hwInside t).symm)
  have hdecomp : ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
      (PParabolic.spaceTimeCylinder D a (a + H)),
      uraw z = F.toFun z + rep z := by
    filter_upwards [] with z
    dsimp [rep]
    ring
  exact ⟨uraw, rep, G, henergy, hboch, hG, hweak, hrep, hdecomp, hshare⟩

private theorem dd34_energy_uniform_bound {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a H : ℝ} (hH : 0 < H) (F : PParabolic.Existence.Replacement.SmoothLifting D a (a + H))
    (S : PParabolic.BoxUnionEnergySolution p hD hDb hH F)
    (uraw : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (henergy : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a (a + H) uraw g)
    (hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H),
      (fun x => uraw (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => S.path.interior t x + F.toFun (x,t.val)) ∧
      (fun x => g (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p F S.correction t) :
    ∃ M : ℝ,
      ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder D a (a + H)), |uraw z| ≤ M := by
  let f : PParabolic.Space n × ℝ → ℝ := F.toFun
  have hPsub :
      ((closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a (a + H))) ⊆
        closure D ×ˢ Icc a (a + H) := by
    intro z hz
    rcases z with ⟨x,t⟩
    change (x,t) ∈ ((closure D ×ˢ ({a} : Set ℝ)) ∪
      (frontier D ×ˢ Icc a (a + H))) at hz
    rcases hz with hz | hz
    · rcases hz with ⟨hx, ht⟩
      have hta : t = a := Set.mem_singleton_iff.mp ht
      subst t
      exact ⟨hx, le_rfl, le_add_of_nonneg_right hH.le⟩
    · exact ⟨frontier_subset_closure hz.1, hz.2⟩
  have hf : ContinuousOn f
      ((closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a (a + H))) :=
    F.smooth.continuousOn.mono (hPsub.trans F.contains)
  let Fseq : ℕ → PParabolic.Existence.Replacement.SmoothLifting D a (a + H) := fun _ => F
  let Sseq : ∀ j : ℕ, PParabolic.BoxUnionEnergySolution p hD hDb hH (Fseq j) := fun _ => S
  have hconv : ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
      ∀ z ∈ (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a (a + H)),
        |(Fseq j).toFun z - f z| < ε := by
    intro ε hε
    refine ⟨0, ?_⟩
    intro j hj z hz
    simpa [Fseq, f] using hε
  have hBounds := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd33_lift_boundary_bounds hn p hD hDb hH f hf Fseq hconv Sseq
  dsimp at hBounds
  obtain ⟨M, _hMpos, _hFbound, hsolBound, _hlocal⟩ := hBounds
  have hboundTime : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H),
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, |uraw (x,t.val)| ≤ M := by
    filter_upwards [hshare,
      Filter.Eventually.of_forall (fun t => hsolBound 0 (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))]
      with t ht hb
    filter_upwards [ht.1, hb] with x hx hbx
    have hbx' : |S.path.interior t x + F.toFun (x,t.val)| ≤ M := by
      simpa [PParabolic.FunctionSpaces.Evolution.HPath.interior, Sseq, Fseq] using hbx
    rw [hx]
    exact hbx'
  have hsandwich : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H),
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 - M - 0 ≤ uraw (x,t.val) ∧
        uraw (x,t.val) ≤ 0 + M + 0 := by
    filter_upwards [hboundTime] with t ht
    filter_upwards [ht] with x hx
    have habs := abs_le.mp hx
    simpa using habs
  have hM : ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder D a (a + H)), |uraw z| ≤ M := by
    exact (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd33_section_bounds_to_cylinder p uraw g henergy
      (fun _ => 0) continuous_const 0 M M hboundTime hsandwich).1
  exact ⟨M, hM⟩

/-- The energy-solution record supplies the real-time correction,
its continuous path representative, the graph-valued distributional
derivative, and the source weak-solution fields on the same cylinder. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd34_energy_source_binders {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) {a H : ℝ} (hH : 0 < H)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a (a + H))
    (S : PParabolic.BoxUnionEnergySolution p hD hDb hH F) :
    ∃ w : ℝ → PParabolic.MixedGraph p hD,
      MemLp w p.q (volume.restrict (Ioo a (a + H))) ∧
      (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a + H) =>
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t.val)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)] S.path.interior ∧
      ∃ d : ℝ → StrongDual ℝ (PParabolic.MixedGraph p hD),
        MemLp d p.dual.q (volume.restrict (Ioo a (a + H))) ∧
        (∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
          ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
          tsupport φ ⊆ Ioo a (a + H) →
          (∫ t in Ioo a (a + H),
            inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t))
              (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t) =
            -(∫ t in Ioo a (a + H), d t v * φ t)) ∧
        ∃ uraw rep : PParabolic.Space n × ℝ → ℝ, ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p
            (PParabolic.spaceTimeCylinder D a (a + H)) uraw ∧
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.spaceTimeCylinder D a (a + H)) uraw G ∧
          (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D a (a + H)),
            (∫ z in PParabolic.spaceTimeCylinder D a (a + H), PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p uraw G φ z) = 0) ∧
          (∀ᵐ t ∂volume.restrict (Ioo a (a + H)), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
            rep (x,t) = PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t) x) ∧
          (∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
              (PParabolic.spaceTimeCylinder D a (a + H)),
            uraw z = F.toFun z + rep z) ∧
          ∃ M : ℝ,
            ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder D a (a + H)), |uraw z| ≤ M := by
  have hTime := @Wiener.Resolutivity.Dirichlet.dd34_energy_time_adapter n p D hD hDb a H hH F S
  obtain ⟨w, hw, hUrep, hwInside, d, hd, hderiv⟩ := hTime
  have hSpace := @Wiener.Resolutivity.Dirichlet.dd34_energy_space_adapter n p D hD hDb a H hH F S w hwInside
  obtain ⟨uraw, rep, G, henergy, hboch, hG, hweak, hrep, hdecomp, hshare⟩ :=
    hSpace
  have hBound := @Wiener.Resolutivity.Dirichlet.dd34_energy_uniform_bound n hn p D hD hDb a H hH F S
    uraw G henergy hshare
  obtain ⟨M, hM⟩ := hBound
  exact ⟨w, hw, hUrep, d, hd, hderiv,
    uraw, rep, G, hboch, hG, hweak, hrep, hdecomp, M, hM⟩

end Wiener.Resolutivity.Dirichlet
end

