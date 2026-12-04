/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.Equation.Weak.Testing.CappedComparison
public import PParabolic.Existence.Evolution.HomogeneousSemigroup
public import PParabolic.FunctionSpaces.Sobolev.Energy.SourceSpaces
public import PParabolic.GeneralReference.ReferenceDomain
import PParabolic.Supersolutions.Classes
import PParabolic.Analysis.MeasureTheory.IntervalMeasure
import PParabolic.Capacity.Infrastructure.Necessity.HeightComparisonFutureGradientIdentities
import PParabolic.Comparison.Energy.CappedResidual
import PParabolic.Equation.Weak.AveragedResidual.BackwardResidual
import PParabolic.Equation.Weak.AveragedResidual.FluxLimit
import PParabolic.Equation.Weak.AveragedResidual.Pairing
import PParabolic.Equation.Weak.Basic.Integrability
import PParabolic.Equation.Weak.Basic.Restriction
import PParabolic.Existence.LocalEnergy.Weak.AveragedResidual.PositiveDifferencePath
import PParabolic.Existence.Reaction.HomogeneousBoundsProvider
import PParabolic.Regularity.WeakConvergence.BoundedSupersolutionLimit
import PParabolic.Regularity.LocalEnergy.Weak.AveragedResidual.OriginalSourceResidual
import PParabolic.Supersolutions.Continuation.EnergyLimit
import PParabolic.Supersolutions.Continuation.GoodSlices

/-! Signed differences of finite homogeneous continuations and raw supersolutions.-/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace PParabolic.Supersolutions.Internal.Continuation

/-- Almost-everywhere order of the initial data is preserved at every time of
the closed continuation interval (Avelin, Kuusi and Parviainen, *Variational
parabolic capacity*, DOI: 10.3934/dcds.2015.35.5665).
-/
theorem homogeneous_continuation_order {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (T S : ℝ) (hTS : T < S)
    (f g : PParabolic.FunctionSpaces.ValueLp D.carrier)
    (hfg : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier, f x ≤ g x) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime T S,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
        PParabolic.Equation.Evolution.homogeneousPath hn p hp D T f S hTS t x ≤
          PParabolic.Equation.Evolution.homogeneousPath hn p hp D T g S hTS t x := by
  have hpLow : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val :=
    (PParabolic.isEnergyExponent_iff n p).1
      (PParabolic.IsWienerExponent.isEnergyExponent hn p hp)
  have hf := PParabolic.Equation.Evolution.homogeneousPath_spec hn p hp D T f S hTS
  have hg := PParabolic.Equation.Evolution.homogeneousPath_spec hn p hp D T g S hTS
  exact PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution.le_of_initial_le
    hpLow hTS hf.1 hg.1 hfg

private theorem source_extension_eq_on_cylinder {n : ℕ}
    {D : Set (PParabolic.Space n)} {b T : ℝ}
    (hD : IsOpen D) (f : PParabolic.Space n × ℝ → ℝ) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T f =ᵐ[
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T] f := by
  have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T =
      volume.restrict (PParabolic.spaceTimeCylinder D b T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
      PParabolic.spaceTimeCylinder, Measure.prod_restrict, ← Measure.volume_eq_prod]
  rw [hmeasure]
  filter_upwards [ae_restrict_mem ((hD.prod isOpen_Ioo).measurableSet)] with y hy
  simp only [PParabolic.spaceTimeCylinder, Set.mem_prod] at hy
  simp [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension,
    hy.2]

private theorem source_extension_idem {n : ℕ}
    (b T : ℝ) (f : PParabolic.Space n × ℝ → ℝ) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T
      (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T f) =
    PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T f := by
  funext y
  by_cases hy : y.2 ∈ Ioo b T <;>
    simp [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension,
      hy]

private theorem vector_source_extension_eq_on_cylinder {n : ℕ}
    {D : Set (PParabolic.Space n)} {b T : ℝ}
    (hD : IsOpen D) (f : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) :
    (fun y => PParabolic.HilbertVec.ofVec fun i =>
      PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T
        (fun z => f z i) y) =ᵐ[
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T] f := by
  have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T =
      volume.restrict (PParabolic.spaceTimeCylinder D b T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
      PParabolic.spaceTimeCylinder, Measure.prod_restrict, ← Measure.volume_eq_prod]
  rw [hmeasure]
  filter_upwards [ae_restrict_mem ((hD.prod isOpen_Ioo).measurableSet)] with y hy
  simp only [PParabolic.spaceTimeCylinder, Set.mem_prod] at hy
  apply PiLp.ext
  intro i
  simp [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension,
    hy.2]

private theorem source_supersolution_restrict_test {n : ℕ}
    {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {b τ T : ℝ}
    (hbτ : b < τ) (u : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.IsWeakSupersolutionWith p
      (PParabolic.spaceTimeCylinder D b T) u G)
    (φ : PParabolic.Analysis.smoothTestSubmodule
      (PParabolic.spaceTimeCylinder D τ T))
    (hφ : ∀ y, 0 ≤ φ.val y) :
    0 ≤ ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y
      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D τ T := by
  let ψ : PParabolic.Analysis.smoothTestSubmodule
      (PParabolic.spaceTimeCylinder D b T) :=
    ⟨φ.val, φ.property.1, φ.property.2.1, fun y hy => by
      have hy' := φ.property.2.2 hy
      exact ⟨hy'.1, lt_trans hbτ hy'.2.1, hy'.2.2⟩⟩
  have hbig : 0 ≤ ∫ y in PParabolic.spaceTimeCylinder D b T,
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y ∂volume := by
    have h := hu.2 ψ (fun y => hφ y)
    change 0 ≤ ∫ y in PParabolic.spaceTimeCylinder D b T,
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y ∂volume at h
    exact h
  have hsmall : (∫ y in PParabolic.spaceTimeCylinder D τ T,
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y ∂volume) =
      ∫ y in PParabolic.spaceTimeCylinder D b T,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y ∂volume := by
    calc
      (∫ y in PParabolic.spaceTimeCylinder D τ T,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y ∂volume) =
          ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y ∂volume :=
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy =>
          PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
            p u G φ.val (fun hm => hy (φ.property.2.2 hm)))
      _ = ∫ y in PParabolic.spaceTimeCylinder D b T,
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y ∂volume :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy =>
          PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
            p u G φ.val (fun hm => hy (ψ.property.2.2 hm)))).symm
  have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D τ T =
      volume.restrict (PParabolic.spaceTimeCylinder D τ T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
      PParabolic.spaceTimeCylinder, Measure.prod_restrict, ← Measure.volume_eq_prod]
  rw [hmeasure]
  change 0 ≤ ∫ y in PParabolic.spaceTimeCylinder D τ T,
    PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y ∂volume
  rw [hsmall]
  exact hbig


/-- Under the supplied energy and trace hypotheses, the difference of the
continuation and the original raw supersolution satisfies the signed distribution
inequality at cap height one (Avelin, Kuusi and Parviainen, *Variational parabolic
capacity*, DOI: 10.3934/dcds.2015.35.5665).
-/
theorem continue_cap_distribution {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (_hp : PParabolic.IsWienerExponent n p)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    {b τ T M : ℝ} (hbτ : b < τ) (hτT : τ < T) (_hM : 0 ≤ M)
    (u : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.IsWeakSupersolutionWith p
      (PParabolic.spaceTimeCylinder D.carrier b T) u G)
    (hubound : ∀ᵐ y ∂volume.restrict (D.carrier ×ˢ Ioo b T),
      0 ≤ u y ∧ u y ≤ M)
    (hUenergy : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p
      D.carrier b T u G)
    (w : ℝ → PParabolic.SobolevZero p D.geometry.1)
    (hw : MemLp w p.q (volume.restrict (Ioo b T)))
    (hwvalue : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[
        volume.restrict D.carrier] fun x => u (x, t))
    (v : PParabolic.Space n × ℝ → ℝ)
    (K : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (wv : ℝ → PParabolic.SobolevZero p D.geometry.1)
    (_hwv : MemLp wv p.q (volume.restrict (Ioi τ)))
    (hwvvalue : ∀ᵐ t ∂volume.restrict (Ioi τ),
      ((wv t).val.fst : PParabolic.Space n → ℝ) =ᵐ[
        volume.restrict D.carrier] fun x => v (x, t))
    (hwvgradient : ∀ᵐ t ∂volume.restrict (Ioi τ),
      ((wv t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[
        volume.restrict D.carrier] fun x => K (x, t))
    (hvenergy : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p
      D.carrier τ T v K)
    (hvweak : ∀ φ : PParabolic.Analysis.smoothTestSubmodule
        (PParabolic.spaceTimeCylinder D.carrier τ T),
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v K φ.val)
        (volume.restrict (PParabolic.spaceTimeCylinder D.carrier τ T)) ∧
      (∫ y in PParabolic.spaceTimeCylinder D.carrier τ T,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v K φ.val y ∂volume) = 0) :
    PParabolic.Equation.LocalEnergy.Weak.SignedCapDistribution D.carrier τ T 1
      (fun y => v y - u y)
      (fun y => K y - G y)
      (fun y => PParabolic.Equation.pFlux p (K y) - PParabolic.Equation.pFlux p (G y))
      (fun _ => 0) := by
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier τ T
  let Q : PParabolic.Space n × ℝ → ℝ := fun y => v y - u y
  let GQ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y => K y - G y
  let F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
    PParabolic.Equation.pFlux p (K y) - PParabolic.Equation.pFlux p (G y)
  have hUenergyτT : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p
      D.carrier τ T u G :=
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict hUenergy
      (Subset.rfl : D.carrier ⊆ D.carrier) (fun _ ht =>
      ⟨lt_trans hbτ ht.1, ht.2⟩)
  have hQenergy : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p
      D.carrier τ T Q GQ := by
    simpa only [Q, GQ] using
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.sub_value_gradient
        D.geometry.1 D.geometry.2.2.1 hvenergy hUenergyτT
  let Q0 : PParabolic.Space n × ℝ → ℝ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension τ T Q
  let GQ0 : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
    PParabolic.HilbertVec.ofVec fun i =>
      PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension τ T
        (fun z => GQ z i) y
  let F0 : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
    PParabolic.HilbertVec.ofVec fun i =>
      PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension τ T
        (fun z => F z i) y
  have hQ0global : MemLp Q0 p.q ((volume.restrict D.carrier).prod volume) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp
      Q hQenergy.value_memLp
  have hGQ0global : MemLp GQ0 p.q ((volume.restrict D.carrier).prod volume) := by
    apply MemLp.of_eval_piLp
    intro i
    simpa only [GQ0, PParabolic.HilbertVec.ofVec, PiLp.toLp_apply] using
      (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp
        (fun y => GQ y i) (hQenergy.gradient_memLp.eval_piLp i))
  have hFmem : MemLp F p.dual.q μ := by
    exact (PParabolic.Equation.Internal.memLp_pFlux p hvenergy.gradient_memLp).sub
      (PParabolic.Equation.Internal.memLp_pFlux p hUenergyτT.gradient_memLp)
  have hF0global : MemLp F0 p.dual.q ((volume.restrict D.carrier).prod volume) := by
    apply MemLp.of_eval_piLp
    intro i
    simpa only [F0, PParabolic.HilbertVec.ofVec, PiLp.toLp_apply] using
      (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp
        (fun y => F y i) (hFmem.eval_piLp i))
  have hQ0ae : Q0 =ᵐ[μ] Q :=
    source_extension_eq_on_cylinder (D := D.carrier) D.geometry.1 Q
  have hGQ0ae : GQ0 =ᵐ[μ] GQ :=
    vector_source_extension_eq_on_cylinder (D := D.carrier) D.geometry.1 GQ
  have hF0ae : F0 =ᵐ[μ] F :=
    vector_source_extension_eq_on_cylinder (D := D.carrier) D.geometry.1 F
  have hQenergy0 : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p
      D.carrier τ T Q0 GQ0 :=
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae
      (h := hQenergy) hQ0ae.symm hGQ0ae.symm
  have μle : μ ≤ (volume.restrict D.carrier).prod volume := by
    change (volume.restrict D.carrier).prod (volume.restrict (Ioo τ T)) ≤ _
    exact Measure.prod_mono le_rfl Measure.restrict_le_self
  have hQ0cyl : MemLp Q0 p.q μ := hQ0global.mono_measure μle
  have hGQ0cyl : MemLp GQ0 p.q μ := hGQ0global.mono_measure μle
  have hF0cyl : MemLp F0 p.dual.q μ := hF0global.mono_measure μle
  let : IsFiniteMeasure μ := by
    let : IsFiniteMeasure (volume.restrict D.carrier) :=
      isFiniteMeasure_restrict.mpr D.geometry.2.2.1.measure_lt_top.ne
    let : IsFiniteMeasure (volume.restrict (Ioo τ T)) :=
      isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
    dsimp [μ, PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure]
    infer_instance
  have hQcylInt : Integrable Q μ := hQenergy.value_memLp.integrable p.q_one_lt.le
  have hQone : MemLp Q 1 μ := memLp_one_iff_integrable.mpr hQcylInt
  have hQ0one : MemLp Q0 1 ((volume.restrict D.carrier).prod volume) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp
      Q hQone
  have hQ0integrable : Integrable Q0 ((volume.restrict D.carrier).prod volume) :=
    memLp_one_iff_integrable.mp hQ0one
  have hQcoord : ∀ i : Fin n, MemLp (fun y => F0 y i) p.dual.q
      ((volume.restrict D.carrier).prod volume) := by
    intro i
    exact hF0global.eval_piLp i
  have hzeroMem : MemLp (fun _ : PParabolic.Space n × ℝ => (0 : ℝ)) p.dual.q
      ((volume.restrict D.carrier).prod volume) := by
    exact MemLp.zero
  let zU : PParabolic.FunctionSpaces.Evolution.Time τ T →
      PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1 :=
    fun t => PParabolic.FunctionSpaces.DirichletSpace.fromClass
      (hn := hn) (p := p) (ho := D.geometry.1) (hb := D.geometry.2.2.1) (wv t.val)
  let zV : PParabolic.FunctionSpaces.Evolution.Time τ T → PParabolic.Sobolev p D.geometry.1 :=
    fun t => PParabolic.FunctionSpaces.ZeroTraceClass.toSobolev p D.geometry.1 (w t.val)
  have hτTsubset : Ioo τ T ⊆ Ioo b T := by
    intro t ht
    exact ⟨lt_trans hbτ ht.1, ht.2⟩
  have hτIoi : Ioo τ T ⊆ Ioi τ := fun _ ht => ht.1
  have hwvvalueτ : ∀ᵐ t ∂volume.restrict (Ioo τ T),
      ((wv t).val.fst : PParabolic.Space n → ℝ) =ᵐ[
        volume.restrict D.carrier] fun x => v (x,t) :=
    hwvvalue.filter_mono (ae_mono (Measure.restrict_mono_set volume hτIoi))
  have hwvgradientτ : ∀ᵐ t ∂volume.restrict (Ioo τ T),
      ((wv t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[
        volume.restrict D.carrier] fun x => K (x,t) :=
    hwvgradient.filter_mono (ae_mono (Measure.restrict_mono_set volume hτIoi))
  have hUrepReal : ∀ᵐ t ∂volume.restrict (Ioo τ T),
      (fun x => v (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D.carrier]
        (PParabolic.FunctionSpaces.DirichletSpace.fromClass
          (hn := hn) (p := p) (ho := D.geometry.1) (hb := D.geometry.2.2.1) (wv t)).scalarLp ∧
      (fun x => K (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D.carrier]
        (PParabolic.FunctionSpaces.DirichletSpace.fromClass
          (hn := hn) (p := p) (ho := D.geometry.1) (hb := D.geometry.2.2.1) (wv t)).gradientLp := by
    filter_upwards [hwvvalueτ, hwvgradientτ] with t ht hg
    constructor
    · filter_upwards [ht] with x hx
      exact hx.symm
    · filter_upwards [hg] with x hx
      exact hx.symm
  have hUrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure τ T,
      (fun x => v (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D.carrier]
        (zU t).scalarLp ∧
      (fun x => K (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D.carrier]
        (zU t).gradientLp := by
    simpa only [zU] using
      (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr hUrepReal)
  have hraw : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p
      (D.carrier ×ˢ Ioo b T) u G := by
    simpa only [PParabolic.spaceTimeCylinder] using hu.1
  have hsourceTrace :=
    PParabolic.Capacity.Internal.Necessity.zeroTrace_profile_matches_raw_gradient
      p D.geometry.1 D.geometry.2.2.1 u G hraw w hw hwvalue
  have hwvalueτ : ∀ᵐ t ∂volume.restrict (Ioo τ T),
      ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[
        volume.restrict D.carrier] fun x => u (x,t) :=
    hwvalue.filter_mono (ae_mono (Measure.restrict_mono_set volume hτTsubset))
  have hwgradientτ : ∀ᵐ t ∂volume.restrict (Ioo τ T),
      ((w t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[
        volume.restrict D.carrier] fun x => G (x,t) :=
    hsourceTrace.2.filter_mono (ae_mono (Measure.restrict_mono_set volume hτTsubset))
  have hVrepReal : ∀ᵐ t ∂volume.restrict (Ioo τ T),
      (((PParabolic.FunctionSpaces.ZeroTraceClass.toSobolev p (hD := D.geometry.1) (w t)).val.fst :
        PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D.carrier]
          fun x => u (x,t)) ∧
      (((PParabolic.FunctionSpaces.ZeroTraceClass.toSobolev p (hD := D.geometry.1) (w t)).val.snd :
        PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D.carrier]
          fun x => G (x,t)) := by
    filter_upwards [hwvalueτ,hwgradientτ] with t ht hg
    exact ⟨ht,hg⟩
  have hVrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure τ T,
      (((zV t).val.fst : PParabolic.Space n → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => u (x,t.val)) ∧
      (((zV t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => G (x,t.val)) := by
    simpa only [zV] using
      (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr hVrepReal)
  have hsourceBoundTime : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure τ T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
        0 ≤ u (x,t.val) ∧ u (x,t.val) ≤ M := by
    have hbound := PParabolic.Supersolutions.Internal.Continuation.ae_timeSlices_mem_Icc_of_ae
      D b T M u hubound
    have hboundτ : ∀ᵐ t ∂volume.restrict (Ioo τ T),
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
          0 ≤ u (x,t) ∧ u (x,t) ≤ M :=
      hbound.filter_mono (ae_mono (Measure.restrict_mono_set volume hτTsubset))
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr hboundτ
  have hVnonneg : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure τ T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
        0 ≤ (zV t).val.fst x := by
    filter_upwards [hsourceBoundTime,hVrep] with t hb hv
    filter_upwards [hb,hv.1] with x hx hxv
    exact hxv.symm ▸ hx.1
  obtain ⟨z,hzsec⟩ :=
    PParabolic.Existence.Internal.LocalEnergy.Weak.Testing.exists_original_difference_positive_path
      hvenergy hUenergyτT zU zV hUrep hVrep hVnonneg
  have hres : ∀ φ : PParabolic.Analysis.smoothTestSubmodule
      (PParabolic.spaceTimeCylinder D.carrier τ T), (∀ y, 0 ≤ φ.val y) →
      (∫ y, -Q y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y +
        (∑ i, F y i * PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i)
          ∂μ) ≤ 0 := by
    intro φ hφ
    have huineq := source_supersolution_restrict_test hbτ u G hu φ hφ
    have hvEq := hvweak φ
    have huineqμ : 0 ≤ ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y ∂μ := by
      exact huineq
    have hvEqμ : (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v K φ.val y ∂μ) = 0 := by
      simpa [μ, PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
        PParabolic.spaceTimeCylinder, Measure.prod_restrict, ← Measure.volume_eq_prod] using hvEq.2
    have hvi := PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.integrable_weakIntegrand
      (h := hvenergy) D.geometry.2.2.1 φ.property.1 φ.property.2.1
    have hui := PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.integrable_weakIntegrand
      (h := hUenergyτT) D.geometry.2.2.1 φ.property.1 φ.property.2.1
    have halg (y : PParabolic.Space n × ℝ) :
        -Q y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y +
          (∑ i, F y i * PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i) =
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v K φ.val y -
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y := by
      have hi : (∑ i, F y i * PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i) =
          inner ℝ (PParabolic.Equation.pFlux p (K y) - PParabolic.Equation.pFlux p (G y))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y) := by
        rw [PiLp.inner_apply]
        simp only [F, RCLike.inner_apply, conj_trivial]
        apply Finset.sum_congr rfl
        intro i _
        ring
      dsimp only [Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand]
      rw [hi, inner_sub_left]
      ring
    have hqInt : Integrable (fun y =>
        -Q y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y +
          (∑ i, F y i * PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i)) μ := by
      rw [show (fun y =>
        -Q y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y +
          (∑ i, F y i * PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i)) =
        (fun y => PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v K φ.val y -
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y) by
          funext y; exact halg y]
      exact hvi.sub hui
    rw [integral_congr_ae (Eventually.of_forall halg), integral_sub hvi hui]
    linarith
  have hres0 : ∀ φ : PParabolic.Analysis.smoothTestSubmodule
      (PParabolic.spaceTimeCylinder D.carrier τ T), (∀ y, 0 ≤ φ.val y) →
      (∫ y, -Q y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y +
        (∑ i, F y i * PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i) -
          (0 : ℝ) * φ.val y ∂μ) ≤ 0 := by
    intro φ hφ
    simpa only [zero_mul, sub_zero] using hres φ hφ
  have hresDirect : ∀ φ : PParabolic.Analysis.smoothTestSubmodule
      (PParabolic.spaceTimeCylinder D.carrier τ T), (∀ y, 0 ≤ φ.val y) →
      (∫ y, -Q0 y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y +
        (∑ i, F0 y i * PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i) -
          (0 : ℝ) * φ.val y
          ∂(volume.restrict D.carrier).prod volume) ≤ 0 := by
    intro φ hφ
    have h0 := PParabolic.Regularity.Internal.LocalEnergy.Weak.AveragedResidual.zeroExtended_forced_residual
      Q (fun i y => F y i) (fun _ => 0) hres0 φ hφ
    simpa [Q0, F0,
      PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension] using h0
  have hQ0aeProd : Q0 =ᵐ[(volume.restrict D.carrier).prod (volume.restrict (Ioo τ T))] Q := by
    simpa [μ, PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure] using hQ0ae
  have hGQ0aeProd : GQ0 =ᵐ[(volume.restrict D.carrier).prod (volume.restrict (Ioo τ T))] GQ := by
    simpa [μ, PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure] using hGQ0ae
  have hQsectionsReal := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hQ0aeProd
  have hGQsectionsReal := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hGQ0aeProd
  have hQsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure τ T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier, Q0 (x,t.val) = Q (x,t.val) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr hQsectionsReal
  have hGQsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure τ T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
        GQ0 (x,t.val) = GQ (x,t.val) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr hGQsectionsReal
  have hzsec0 : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure τ T,
      ((z t).scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D.carrier]
        (fun x => max (Q0 (x,t.val)) 0) ∧
      ((z t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D.carrier]
        (fun x => if 0 < Q0 (x,t.val) then GQ0 (x,t.val) else 0) := by
    filter_upwards [hzsec,hQsections,hGQsections] with t hz hq hg
    constructor
    · filter_upwards [hz.1,hq] with x hx hqx
      rw [hx,hqx]
    · filter_upwards [hz.2,hq,hg] with x hx hqx hgx
      rw [hx,hqx,hgx]
  have hQ0idem :
      PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension τ T Q0 = Q0 := by
    simpa only [Q0] using source_extension_idem τ T Q
  have hF0idem (i : Fin n) :
      PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension τ T
        (fun y => F0 y i) = fun y => F0 y i := by
    simpa only [F0, PiLp.toLp_apply] using
      source_extension_idem τ T (fun y => F y i)
  have hzeroIdem :
      PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension τ T
        (fun _ : PParabolic.Space n × ℝ => (0 : ℝ)) =
          fun _ : PParabolic.Space n × ℝ => 0 := by
    funext y
    simp [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension]
  have hback : ∀ h : ℝ, 0 < h →
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule
        (PParabolic.spaceTimeCylinder D.carrier (τ + h) T),
        (∀ y, 0 ≤ φ.val y) →
        let μfull := (volume.restrict D.carrier).prod (volume : Measure ℝ)
        let A := fun y : PParabolic.Space n × ℝ =>
          h⁻¹ * (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension τ T Q0 y -
            PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension τ T Q0 (y.1,y.2-h)) * φ.val y +
          (∑ i, PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h
            (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension τ T (fun y => F0 y i) (y.1,t)) y.2 *
            PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i) -
          PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h
            (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension τ T (fun _ => (0 : ℝ)) (y.1,t)) y.2 * φ.val y
        Integrable A μfull ∧ (∫ y, A y ∂μfull) ≤ 0 := by
    intro h hh φ hφ
    have hbackDirect := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.backwardDifference_forced_residual
      p Q0 (fun i y => F0 y i) (fun _ => 0)
      hQ0global hQ0integrable hQcoord hzeroMem hresDirect hh φ hφ
    simpa only [hQ0idem, fun i => hF0idem i, hzeroIdem] using hbackDirect
  have hzeroCyl : MemLp (fun _ : PParabolic.Space n × ℝ => (0 : ℝ)) p.dual.q μ := by
    exact MemLp.zero
  have hdist0 : PParabolic.Equation.LocalEnergy.Weak.SignedCapDistribution D.carrier τ T 1
      Q0 GQ0 F0 (fun _ => 0) :=
    PParabolic.Comparison.Energy.signedCapDistribution_of_backward_residual
      (D := D.carrier) hn p D.geometry.1 D.geometry.2.2.1
      (b := τ) (T := T) (k := 1) hτT (by norm_num) Q0 GQ0 F0 (fun _ => 0)
      hQenergy0 hF0cyl hzeroCyl z hzsec0 hback
  ·
    change PParabolic.Equation.LocalEnergy.Weak.SignedCapDistribution D.carrier τ T 1 Q GQ F (fun _ => 0)
    rcases hdist0 with ⟨hEi,hFi,hRi,hineq⟩
    have hcapEq : (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (Q0 y)) =ᵐ[μ]
        fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (Q y) := by
      filter_upwards [hQ0ae] with y hy
      simp [hy]
    have hGCeq : (fun y => if 0 < Q0 y ∧ Q0 y < 1 then GQ0 y else 0) =ᵐ[μ]
        fun y => if 0 < Q y ∧ Q y < 1 then GQ y else 0 := by
      filter_upwards [hQ0ae,hGQ0ae] with y hy hg
      simp [hy,hg]
    have hEi' : Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (Q y)) μ :=
      hEi.congr hcapEq
    have hFi' : Integrable (fun y => inner ℝ (F y)
        (if 0 < Q y ∧ Q y < 1 then GQ y else 0)) μ := by
      apply hFi.congr
      filter_upwards [hF0ae,hGCeq] with y hf hg
      simp [hf,hg]
    have hRi' : Integrable (fun y => (0 : ℝ) *
        PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart 1 (Q y)) μ := by
      simp
    refine ⟨hEi',hFi',hRi',?_⟩
    intro θ hθ hcθ hsθ hθ01
    have hleft : (∫ y, inner ℝ (F y)
        (θ y.2 • (if 0 < Q y ∧ Q y < 1 then GQ y else 0)) ∂μ) =
        ∫ y, inner ℝ (F0 y)
        (θ y.2 • (if 0 < Q0 y ∧ Q0 y < 1 then GQ0 y else 0)) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hF0ae,hGCeq] with y hf hg
      simp [hf,hg]
    have hright : (∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (Q y) * deriv θ y.2 ∂μ) =
        ∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (Q0 y) * deriv θ y.2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [hcapEq] with y hy
      simp [hy]
    have hineq' := hineq θ hθ hcθ hsθ hθ01
    simp only [zero_mul, integral_zero, add_zero] at hineq'
    rw [← hleft, ← hright] at hineq'
    simpa only [Function.comp_apply, zero_mul, integral_zero, add_zero] using hineq'


end PParabolic.Supersolutions.Internal.Continuation
