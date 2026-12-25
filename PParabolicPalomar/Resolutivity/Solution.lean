/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PParabolicPalomar.Resolutivity.Vocabulary
import PParabolic.Coefficient.Resolutivity.IsResolutive
import PParabolic.Coefficient.Resolutivity.IsResolutiveOfLocal

/-!
# Resolutivity via the library theorems

The standalone vocabulary uses the same underlying spatial coordinates, flux
vectors, test functions and graphs of Sobolev classes as the library.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace PParabolicPalomar.Resolutivity

variable {n : ℕ}

private def Exponent.toLibrary (p : Exponent) : PParabolic.Exponent :=
  ⟨p.val, p.one_lt⟩

private def PerronDomain.toLibrary (Θ : PerronDomain n) : PParabolic.Coefficient.PerronDomain n :=
  ⟨Θ.carrier, Θ.isOpen, Θ.nonempty, Θ.isBounded⟩

private theorem IsResolutivityStructure.toLibrary {p : Exponent} {ν Λ : ℝ}
    {A : StructureOperator n} (h : IsResolutivityStructure p ν Λ A) :
    PParabolic.IsResolutivityStructure p.toLibrary ν Λ A where
  ν_pos := h.ν_pos
  Λ_pos := h.Λ_pos
  measurable := h.measurable
  continuous := h.continuous
  coercive := h.coercive
  growth := h.growth
  strictMono := h.strictMono
  odd := h.odd
  uniformContinuous := h.uniformContinuous

private theorem IsLocalResolutivityStructure.toLibrary {p : Exponent} {ν Λ : ℝ}
    {U : Set (Space n × ℝ)} {A : StructureOperator n}
    (h : IsLocalResolutivityStructure p ν Λ U A) :
    PParabolic.Coefficient.IsLocalResolutivityStructure p.toLibrary ν Λ U A where
  ν_pos := h.ν_pos
  Λ_pos := h.Λ_pos
  measurable := h.measurable
  continuous := h.continuous
  coercive := h.coercive
  growth := h.growth
  strictMono := h.strictMono
  odd := h.odd
  uniformContinuous := h.uniformContinuous

section Weak

variable {p : Exponent} {A : StructureOperator n} {U : Set (Space n × ℝ)}
  {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}

private theorem hasWeakGradientOn_iff {D : Set (Space n)} {w : Space n → ℝ}
    {H : Space n → HilbertVec n} (hD : IsOpen D) (hw : MemLp w p.q (volume.restrict D))
    (hH : MemLp H p.q (volume.restrict D)) :
    HasWeakGradientOn D w (fun x i => H x i) ↔
      PParabolic.FunctionSpaces.HasWeakGradientOn D w (fun x i => H x i) :=
  have hp : 1 ≤ p.q := (inferInstance : Fact (1 ≤ p.q)).out
  ⟨fun h => h.2.2.2, fun h =>
    ⟨hD, locallyIntegrableOn_of_locallyIntegrable_restrict (hw.locallyIntegrable hp),
      fun i => locallyIntegrableOn_of_locallyIntegrable_restrict
        ((hH.continuousLinearMap_comp (PiLp.proj (𝕜 := ℝ) 2 _ i)).locallyIntegrable hp), h⟩⟩

private theorem hasEnergyOn_iff {D : Set (Space n)} {b T : ℝ}
    (hD : IsOpen D) (hb : b < T) (hc : IsCompact (closure (spaceTimeCylinder hD hb))) :
    HasEnergyOn p hD hb u G ↔ PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p.toLibrary D b T u G := by
  refine ⟨fun h => ⟨h.value_memLp, h.gradient_memLp, h.weakGradient.mono fun _ ht => ht.2.2.2⟩, ?_⟩
  intro h
  have hBounded : Bornology.IsBounded D :=
    (hc.isBounded.subset subset_closure).fst_of_prod (nonempty_Ioo.mpr hb)
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hBounded.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo b T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  refine ⟨h.value_memLp, h.gradient_memLp, ?_⟩
  filter_upwards [PParabolic.Analysis.Internal.ae_memLp_sections p.toLibrary h.value_memLp,
    PParabolic.Analysis.Internal.ae_memLp_sections p.toLibrary h.gradient_memLp,
    h.weakGradient] with t hu hG hgrad
  exact (hasWeakGradientOn_iff (p := p) hD hu hG).mpr hgrad

private theorem hasCoherentSpatialGradient_iff (hU : IsOpen U) :
    HasCoherentSpatialGradient p hU u G ↔
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p.toLibrary U u G :=
  ⟨fun h => ⟨h.1, fun D hD b T hb hc hU => (hasEnergyOn_iff hD hb hc).mp (h.2 D hD b T hb hc hU)⟩,
    fun h => ⟨h.1, fun D hD b T hb hc hU => (hasEnergyOn_iff hD hb hc).mpr (h.2 D hD b T hb hc hU)⟩⟩

private theorem sobolevGraph_eq {D : Set (Space n)} (hD : IsOpen D) :
    sobolevGraph p hD =
      (↑(PParabolic.FunctionSpaces.Internal.sobolevGraph p.toLibrary hD) :
        Set (PParabolic.FunctionSpaces.SobolevLpPair p.toLibrary D)) :=
  Set.ext fun z => hasWeakGradientOn_iff (p := p) hD (Lp.memLp z.fst) (Lp.memLp z.snd)

private theorem localProfile_iff {D : Set (Space n)} (hD : IsOpen D) {b T : ℝ} :
    (∃ z : ℝ → sobolevGraph p hD, MemLp z p.q (volume.restrict (Ioo b T)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo b T),
        ((z t).val.fst : Space n → ℝ) =ᵐ[volume.restrict D] fun x => u (x, t)) ↔
    (∃ z : ℝ → PParabolic.Sobolev p.toLibrary hD, MemLp z p.q (volume.restrict (Ioo b T)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo b T),
        ((z t).val.fst : Space n → ℝ) =ᵐ[volume.restrict D] fun x => u (x, t)) := by
  let e := Homeomorph.setCongr (sobolevGraph_eq (p := p) hD)
  constructor
  · rintro ⟨z, hz, hzu⟩
    exact ⟨e ∘ z, hz.congr_eNorm (e.continuous.comp_aestronglyMeasurable hz.aestronglyMeasurable)
      (Eventually.of_forall fun _ => rfl), hzu⟩
  · rintro ⟨z, hz, hzu⟩
    exact ⟨e.symm ∘ z, hz.congr_eNorm (e.symm.continuous.comp_aestronglyMeasurable hz.aestronglyMeasurable)
      (Eventually.of_forall fun _ => rfl), hzu⟩

private theorem hasLocalBochnerSobolev_iff (hU : IsOpen U) :
    HasLocalBochnerSobolev p hU u ↔ PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p.toLibrary U u :=
  ⟨fun h => ⟨h.1, fun D hD b T hb hc hU => (localProfile_iff hD).mp (h.2 D hD b T hb hc hU)⟩,
    fun h => ⟨h.1, fun D hD b T hb hc hU => (localProfile_iff hD).mpr (h.2 D hD b T hb hc hU)⟩⟩

private theorem weakData_iff :
    WeakData p A U u G ↔ PParabolic.Coefficient.WeakData p.toLibrary A U u G 0 :=
  ⟨fun h => ⟨h.isOpen, (hasLocalBochnerSobolev_iff h.isOpen).mp h.localBochnerSobolev,
      (hasCoherentSpatialGradient_iff h.isOpen).mp h.coherent, h.integrableTests, MemLp.zero⟩,
    fun h => ⟨h.isOpen, (hasLocalBochnerSobolev_iff h.isOpen).mpr h.localBochnerSobolev,
      (hasCoherentSpatialGradient_iff h.isOpen).mpr h.coherent, h.integrableTests⟩⟩

private theorem isWeakSupersolution_iff :
    IsWeakSupersolution p A U u ↔ PParabolic.Coefficient.IsWeakSupersolution p.toLibrary A U u 0 := by
  simp only [IsWeakSupersolution, PParabolic.Coefficient.IsWeakSupersolution,
    PParabolic.Coefficient.IsWeakSupersolutionWith, Pi.zero_apply, zero_mul, integral_zero]
  exact ⟨fun ⟨G, h, hφ⟩ => ⟨G, weakData_iff.mp h, hφ⟩,
    fun ⟨G, h, hφ⟩ => ⟨G, weakData_iff.mpr h, hφ⟩⟩

private theorem isWeakSubsolution_iff :
    IsWeakSubsolution p A U u ↔ PParabolic.Coefficient.IsWeakSubsolution p.toLibrary A U u 0 := by
  simp only [IsWeakSubsolution, PParabolic.Coefficient.IsWeakSubsolution,
    PParabolic.Coefficient.IsWeakSubsolutionWith, Pi.zero_apply, zero_mul, integral_zero]
  exact ⟨fun ⟨G, h, hφ⟩ => ⟨G, weakData_iff.mp h, hφ⟩,
    fun ⟨G, h, hφ⟩ => ⟨G, weakData_iff.mpr h, hφ⟩⟩

private theorem isWeakSolution_iff :
    IsWeakSolution p A U u ↔ PParabolic.Coefficient.IsWeakSolution p.toLibrary A U u 0 := by
  simp only [IsWeakSolution, IsWeakSolutionWith, PParabolic.Coefficient.IsWeakSolution,
    PParabolic.Coefficient.IsWeakSolutionWith, Pi.zero_apply, zero_mul, integral_zero]
  exact ⟨fun ⟨G, h, hφ⟩ => ⟨G, weakData_iff.mp h, hφ⟩,
    fun ⟨G, h, hφ⟩ => ⟨G, weakData_iff.mpr h, hφ⟩⟩

private theorem isParabolic_iff :
    IsParabolic p A U u ↔ PParabolic.Coefficient.IsParabolic p.toLibrary A U u :=
  and_congr Iff.rfl isWeakSolution_iff

end Weak

section Perron

variable {p : Exponent} {A : StructureOperator n} {U : Set (Space n × ℝ)}
  {Θ : PerronDomain n}

private theorem isSuperparabolic_iff (hU : IsOpen U) {v : Space n × ℝ → EReal} :
    IsSuperparabolic p A U v ↔ PParabolic.Coefficient.Internal.IsSuperparabolic p.toLibrary A U v := by
  simp only [IsSuperparabolic, PParabolic.Coefficient.Internal.IsSuperparabolic,
    isParabolic_iff, hU, true_and]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
  exact ⟨fun h a b s t hab hst => h ⟨a, b, s, t, hab, hst⟩,
    fun h Q => h Q.a Q.b Q.s Q.t Q.spatial_lt Q.time_lt⟩

private theorem isSubparabolic_iff (hU : IsOpen U) {v : Space n × ℝ → EReal} :
    IsSubparabolic p A U v ↔ PParabolic.Coefficient.Internal.IsSubparabolic p.toLibrary A U v :=
  isSuperparabolic_iff hU

private theorem upperPerronClass_toLibrary (f : C(frontier Θ.carrier, ℝ)) :
    upperPerronClass p A Θ f = PParabolic.Coefficient.upperPerronClass p.toLibrary A Θ.toLibrary f :=
  Set.ext fun _ => and_congr (isSuperparabolic_iff Θ.isOpen) Iff.rfl

private theorem lowerPerronClass_toLibrary (f : C(frontier Θ.carrier, ℝ)) :
    lowerPerronClass p A Θ f = PParabolic.Coefficient.lowerPerronClass p.toLibrary A Θ.toLibrary f :=
  Set.ext fun _ => and_congr (isSubparabolic_iff Θ.isOpen) Iff.rfl

private theorem upperPerronEnvelope_toLibrary (f : C(frontier Θ.carrier, ℝ)) :
    upperPerronEnvelope p A Θ f =
      PParabolic.Coefficient.upperPerronEnvelope p.toLibrary A Θ.toLibrary f := by
  funext z
  change (⨅ v : upperPerronClass p A Θ f, v.val z.val) =
    ⨅ v : PParabolic.Coefficient.upperPerronClass p.toLibrary A Θ.toLibrary f, v.val z.val
  rw [upperPerronClass_toLibrary]

private theorem lowerPerronEnvelope_toLibrary (f : C(frontier Θ.carrier, ℝ)) :
    lowerPerronEnvelope p A Θ f =
      PParabolic.Coefficient.lowerPerronEnvelope p.toLibrary A Θ.toLibrary f := by
  funext z
  change (⨆ v : lowerPerronClass p A Θ f, v.val z.val) =
    ⨆ v : PParabolic.Coefficient.lowerPerronClass p.toLibrary A Θ.toLibrary f, v.val z.val
  rw [lowerPerronClass_toLibrary]

private theorem isResolutive_iff (f : C(frontier Θ.carrier, ℝ)) :
    IsResolutive p A Θ f ↔ PParabolic.Coefficient.IsResolutive p.toLibrary A Θ.toLibrary f := by
  unfold IsResolutive PParabolic.Coefficient.IsResolutive
  rw [upperPerronEnvelope_toLibrary, lowerPerronEnvelope_toLibrary]
  rfl

end Perron

public section

/-- Theorem 1.5 for a supplied global representative. -/
theorem isResolutive (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ) (A : StructureOperator n)
    [IsResolutivityStructure p ν Λ A]
    (Θ : PerronDomain n) (f : C(frontier Θ.carrier, ℝ)) :
    IsResolutive p A Θ f := by
  let : PParabolic.IsResolutivityStructure p.toLibrary ν Λ A :=
    IsResolutivityStructure.toLibrary ‹IsResolutivityStructure p ν Λ A›
  exact (isResolutive_iff f).mpr
    (PParabolic.Coefficient.isResolutive hn p.toLibrary ν Λ A Θ.toLibrary f)

/-- Theorem 1.5 with the structure imposed on the given domain. -/
theorem isResolutive_of_local (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ) (A : StructureOperator n)
    (Θ : PerronDomain n) (hA : IsLocalResolutivityStructure p ν Λ Θ.carrier A)
    (f : C(frontier Θ.carrier, ℝ)) : IsResolutive p A Θ f :=
  (isResolutive_iff f).mpr
    (PParabolic.Coefficient.isResolutive_of_local hn p.toLibrary ν Λ A Θ.toLibrary hA.toLibrary f)

end

end PParabolicPalomar.Resolutivity
