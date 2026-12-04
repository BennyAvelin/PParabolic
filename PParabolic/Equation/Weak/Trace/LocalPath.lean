/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Weak.Trace.ProductTest
public import PParabolic.Equation.Weak.Trace.Flux
public import PParabolic.Equation.Weak.Trace.WeakIdentity
public import PParabolic.FunctionSpaces.TimeDependent.GelfandEnergyPath
public import PParabolic.FunctionSpaces.TimeDependent.FullEnergy
import PParabolic.FunctionSpaces.TimeDependent.TimeIntegral
import PParabolic.Equation.Evolution.CellReaction
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.Trace
end Wiener.LocalEnergy.Weak.Trace


/-! Local weak solutions produce actual localized closed energy paths on every
interior time window. Original data have neither a dual derivative nor an H path.
The compact spatial multiplier supplies the required Dirichlet profile. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff
namespace Wiener.LocalEnergy.Weak.Trace
open Evolution

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.timeInclusion_measurePreserving (b T : ℝ) :
    MeasurePreserving (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
      (volume.restrict (Ioo b T)) :=
  ⟨measurable_subtype_coe, map_comap_subtype_coe measurableSet_Ioo volume⟩

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.memLp_on_spaceTime {X : Type*} [NormedAddCommGroup X]
    {f : PParabolic.Space n × ℝ → X} {r : ℝ≥0∞}
    (hf : MemLp f r (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)) :
    MemLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => f (y.1,y.2.val)) r
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
  exact hf.comp_measurePreserving
    ((MeasurePreserving.id (PParabolic.FunctionSpaces.spatialMeasure D)).prod (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.timeInclusion_measurePreserving b T))

/-- The scalar class of the actual smooth Dirichlet element. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.ofSupportedSmooth_scalar_ae
    (ψ : PParabolic.Space n → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ D) :
    (PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth (hn := hn) (p := p) (ho := ho) (hb := hb)
      ψ hψ hcψ hsψ).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ψ :=
  ((hψ.continuous.memLp_of_hasCompactSupport hcψ).restrict D).coeFn_toLp

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.ofSupportedSmooth_gradient_ae
    (ψ : PParabolic.Space n → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ D) :
    (PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth (hn := hn) (p := p) (ho := ho) (hb := hb)
      ψ hψ hcψ hsψ).gradientLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] PParabolic.FunctionSpaces.smoothSpatialGradient ψ :=
  (PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p hψ hcψ).coeFn_toLp

/-- Inner-cylinder assembly. The full energy used here is only raw Lp and
spatial weak-gradient membership, with no H path or temporal derivative. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.exists_cutoff_energyPath_of_energyOn
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    {V : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p D b T V G) (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V G)
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, |V y| ≤ M)
    (q : PParabolic.Space n → ℝ) (hq : ContDiff ℝ (⊤ : ℕ∞) q)
    (hcq : HasCompactSupport q) (hsq : tsupport q ⊆ D) :
    ∃ (P : PParabolic.FunctionSpaces.Evolution.HPath D b T) (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
      (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb),
      PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp P z d ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (P.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          fun x => q x * V (x,t.val)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          fun x => q x • G (x,t.val) + V (x,t.val) • PParabolic.FunctionSpaces.smoothSpatialGradient q x) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
        d t v = -(∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t.val)))
          (q x • v.gradientLp x + v.scalarLp x • PParabolic.FunctionSpaces.smoothSpatialGradient q x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D)) := by
  obtain ⟨z₀, hz₀, hshare₀⟩ := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.exists_profile (h := hE) ho hb)
  let zf : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho := fun t => z₀ t.val
  have hz : MemLp zf p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.memLp_on_time hz₀
  have hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ((zf t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => V (x,t.val)) ∧
      ((zf t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => G (x,t.val)) := by
    exact (ae_restrict_iff_subtype measurableSet_Ioo).mp hshare₀
  have hrawbound : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, |V (x,t.val)| ≤ M :=
    (ae_restrict_iff_subtype measurableSet_Ioo).mp (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hbound)
  have hzbound : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      |(zf t).val.fst x| ≤ M := by
    filter_upwards [hshare, hrawbound] with t ht hMt
    filter_upwards [ht.1, hMt] with x hx hMx
    rw [hx]
    exact hMx
  have hq₁ : ContDiff ℝ 1 q := hq.of_le (by simp)
  let w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb := fun t =>
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffMultiplier hn hb q hq₁ hcq hsq (zf t)
  have hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.memLp_cutoffProfile q hq₁ hcq hsq hz
  have hH : MemLp (fun t => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (w t)) ∞ (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.memLp_infty_cutoffValue hp q hq₁ hcq hsq hz hM hzbound
  obtain ⟨d, hd, hdphys⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.exists_localizedFlux_of_raw (hn := hn) (ho := ho) (hb := hb)
    q hq₁ hcq hsq (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.memLp_on_spaceTime hE.gradient_memLp)
  have hweak : ∀ (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, inner ℝ (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (w t))
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.weakIdentity_of_supportedSmooth hp hH hd
    intro ψ hψ hcψ hsψ φ hφ hcφ hsφ
    let v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb := PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth ψ hψ hcψ hsψ
    have hprod := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest_identity hb h hE (q * ψ) (hq.mul hψ)
      (hcq.mul_right) (tsupport_mul_subset_left.trans hsq) φ hφ hcφ hsφ
    have hleft : (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, inner ℝ (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (w t))
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        ∫ t in Ioo b T, (∫ x, V (x,t) * (q * ψ) x ∂PParabolic.FunctionSpaces.spatialMeasure D) * deriv φ t := by
      rw [← PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp]
      apply integral_congr_ae
      filter_upwards [hshare] with t ht
      congr 1
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hp (w t),
        PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffElement_value_ae hn hb q hq₁ hcq hsq (zf t), ht.1,
        PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hp v, PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.ofSupportedSmooth_scalar_ae ψ hψ hcψ hsψ]
        with x hx hqx hVx hvx hψx
      change (w t).scalarLp x = q x * (zf t).val.fst x at hqx
      rw [hx, hqx, hVx, hvx, hψx]
      simp only [Real.inner_apply, Pi.mul_apply]
      ring
    have hright : -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        ∫ t in Ioo b T, (∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t)))
          (PParabolic.FunctionSpaces.smoothSpatialGradient (q * ψ) x) ∂PParabolic.FunctionSpaces.spatialMeasure D) * φ t := by
      rw [← PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp, ← integral_neg]
      apply integral_congr_ae
      filter_upwards [hdphys] with t ht
      rw [(ht v).2]
      simp only [neg_mul, neg_neg]
      congr 1
      apply integral_congr_ae
      filter_upwards [PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.ofSupportedSmooth_scalar_ae ψ hψ hcψ hsψ,
        PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.ofSupportedSmooth_gradient_ae ψ hψ hcψ hsψ] with x hψx hgψx
      change v.scalarLp x = ψ x at hψx
      change v.gradientLp x = PParabolic.FunctionSpaces.smoothSpatialGradient ψ x at hgψx
      rw [hψx, hgψx, PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.smoothSpatialGradient_mul hq hψ]
    exact hleft.trans (hprod.trans hright.symm)
  obtain ⟨P, ⟨hPw, _, hPd, _⟩, _⟩ :=
    PParabolic.FunctionSpaces.Internal.Evolution.existsUnique_gelfand_energy_path hp hbt hw hd hH hweak
  let z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho := fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.dirichletToSobolev (w t)
  have hzfinal : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.dirichletToSobolev.comp_memLp' hw
  have hval : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ((z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] P.interior t := by
    filter_upwards [hPw] with t ht
    exact (PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hp (w t)).symm.trans
      (Filter.EventuallyEq.of_eq (congrArg (fun a : PParabolic.FunctionSpaces.ValueLp D => (a : PParabolic.Space n → ℝ)) ht))
  refine ⟨P, z, d, ⟨hzfinal, hd, hval, hPd⟩, ?_, ?_, ?_⟩
  · filter_upwards [hval, hshare] with t hPt hzt
    apply hPt.symm.trans
    filter_upwards [PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffElement_value_ae hn hb q hq₁ hcq hsq (zf t), hzt.1]
      with x hx hVx
    change (z t).val.fst x = q x * (zf t).val.fst x at hx
    rw [hx, hVx]
  · filter_upwards [hshare] with t hzt
    filter_upwards [PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffElement_gradient_ae hn hb q hq₁ hcq hsq (zf t),
      hzt.1, hzt.2] with x hx hVx hGx
    change (z t).val.snd x = q x • (zf t).val.snd x +
      (zf t).val.fst x • PParabolic.FunctionSpaces.smoothSpatialGradient q x at hx
    rw [hx, hVx, hGx]
  · filter_upwards [hdphys] with t ht
    exact fun v => (ht v).2

/-- Literal local weak data suffice on every compactly contained spatial region
and every interior time window. No closed-[b,T] energy datum is a premise. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.exists_local_cutoff_energyPath
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {V : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p D b T V G)
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, |V y| ≤ M)
    (U : Set (PParabolic.Space n)) (hU : IsOpen U) (hcU : IsCompact (closure U))
    (hUD : closure U ⊆ D) (a c : ℝ) (hba : b < a) (hac : a < c) (hcT : c < T)
    (q : PParabolic.Space n → ℝ) (hq : ContDiff ℝ (⊤ : ℕ∞) q)
    (hcq : HasCompactSupport q) (hsq : tsupport q ⊆ U) :
    ∃ (P : PParabolic.FunctionSpaces.Evolution.HPath U a c) (z : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.Sobolev p hU)
      (d : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hU (hcU.isBounded.subset subset_closure)),
      PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p hU (hcU.isBounded.subset subset_closure) hp P z d ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
        (P.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U]
          fun x => q x * V (x,t.val)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
        ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U]
          fun x => q x • G (x,t.val) + V (x,t.val) • PParabolic.FunctionSpaces.smoothSpatialGradient q x) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p hU
          (hcU.isBounded.subset subset_closure),
        d t v = -(∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t.val)))
          (q x • v.gradientLp x + v.scalarLp x • PParabolic.FunctionSpaces.smoothSpatialGradient q x)
          ∂PParabolic.FunctionSpaces.spatialMeasure U)) := by
  have hE := h.toHasLocalEnergy.localEnergy U hU hcU hUD a c hba hac hcT
  have hinner := (PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution.Internal.restrict (h := h) (subset_closure.trans hUD) hba.le hcT.le)
  have hMinner := ae_mono (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (subset_closure.trans hUD)
    (fun _ ht => ⟨hba.trans ht.1, ht.2.trans hcT⟩)) hbound
  exact PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.exists_cutoff_energyPath_of_energyOn hp hac hinner hE hM hMinner q hq hcq hsq

end Wiener.LocalEnergy.Weak.Trace
end
