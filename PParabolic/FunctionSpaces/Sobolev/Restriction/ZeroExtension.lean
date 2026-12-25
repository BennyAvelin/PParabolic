/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.API.ExponentGuards

public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletSpace
public import PParabolic.FunctionSpaces.Sobolev.CompactSobolevLocality
public import PParabolic.FunctionSpaces.Sobolev.GlobalSobolevChain
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
namespace Wiener
end Wiener
namespace Wiener.DirichletSpace
end Wiener.DirichletSpace


/-! Zero extension between the actual approximation-defined Dirichlet spaces.
The extension retains the same compact smooth approximants and is isometric
for the physical gradient norm. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.DirichletSpace


variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {U D : Set (PParabolic.Space n)}
  {hoU : IsOpen U} {hbU : Bornology.IsBounded U}
  {hoD : IsOpen D} {hbD : Bornology.IsBounded D}

include hoU in
theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.zeroExtension_indicator_ae {E : Type*} [Zero E] {f g : PParabolic.Space n → E}
    (h : f =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U] g) :
    U.indicator f =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] U.indicator g :=
  ae_mono Measure.restrict_le_self
    ((ae_eq_restrict_iff_indicator_ae_eq hoU.measurableSet).1 h)

include hoU in
theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.zeroExtension_eLpNorm_indicator (hUD : U ⊆ D) {E : Type*}
    [NormedAddCommGroup E] (f : PParabolic.Space n → E) :
    eLpNorm (U.indicator f) p.q (PParabolic.FunctionSpaces.spatialMeasure D) =
      eLpNorm f p.q (PParabolic.FunctionSpaces.spatialMeasure U) := by
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hoU.measurableSet.nullMeasurableSet,
    PParabolic.FunctionSpaces.spatialMeasure, Measure.restrict_restrict_of_subset hUD]

/-- Zero extension of a genuine W10 witness uses precisely its original
compact smooth approximants. -/
def _root_.PParabolic.FunctionSpaces.DirichletSpace.zeroExtensionWitness (hUD : U ⊆ D) (w : PParabolic.FunctionSpaces.W10pFunction U p.q) :
    PParabolic.FunctionSpaces.W10pFunction D p.q := by
  have hv : MemLp (U.indicator w.toFun) p.q (PParabolic.FunctionSpaces.spatialMeasure D) :=
    ((memLp_indicator_iff_restrict hoU.measurableSet.nullMeasurableSet).2 w.memLp).restrict D
  have hg (i : Fin n) : MemLp (U.indicator (fun x => w.grad x i)) p.q
      (PParabolic.FunctionSpaces.spatialMeasure D) :=
    ((memLp_indicator_iff_restrict hoU.measurableSet.nullMeasurableSet).2 (w.gradMemLp i)).restrict D
  have hvzero (k : ℕ) {x : PParabolic.Space n} (hx : x ∉ U) : w.approx k x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hs => hx (w.approx_support_subset k hs))
  have hgzero (k : ℕ) (i : Fin n) {x : PParabolic.Space n} (hx : x ∉ U) :
      fderiv ℝ (w.approx k) x (PParabolic.FunctionSpaces.Internal.basisVec i) = 0 :=
    image_eq_zero_of_notMem_tsupport
      (f := fun y => fderiv ℝ (w.approx k) y (PParabolic.FunctionSpaces.Internal.basisVec i))
      (fun hs => hx (((tsupport_fderiv_apply_subset ℝ (PParabolic.FunctionSpaces.Internal.basisVec i)).trans
        (w.approx_support_subset k)) hs))
  have hval : Tendsto (fun k => eLpNorm
      (fun x => w.approx k x - U.indicator w.toFun x) p.q (PParabolic.FunctionSpaces.spatialMeasure D))
      atTop (𝓝 0) := by
    apply w.tendsto_approx.congr
    intro k
    rw [← PParabolic.FunctionSpaces.DirichletSpace.zeroExtension_eLpNorm_indicator (hoU := hoU) hUD]
    congr 1
    funext x
    by_cases hx : x ∈ U
    · simp only [indicator_of_mem hx]
    · simp only [indicator_of_notMem hx, hvzero k hx, sub_zero]
  have hgrad (i : Fin n) : Tendsto (fun k => eLpNorm
      (fun x => fderiv ℝ (w.approx k) x (PParabolic.FunctionSpaces.Internal.basisVec i) -
        U.indicator (fun y => w.grad y i) x) p.q (PParabolic.FunctionSpaces.spatialMeasure D))
      atTop (𝓝 0) := by
    apply (w.tendsto_approx_grad i).congr
    intro k
    rw [← PParabolic.FunctionSpaces.DirichletSpace.zeroExtension_eLpNorm_indicator (hoU := hoU) hUD]
    congr 1
    funext x
    by_cases hx : x ∈ U
    · simp only [indicator_of_mem hx]
    · simp only [indicator_of_notMem hx, hgzero k i hx, sub_zero]
  refine
    { toFun := U.indicator w.toFun
      grad := fun x i => U.indicator (fun y => w.grad y i) x
      memLp := hv
      gradMemLp := hg
      hasWeakGradient := ?_
      approx := w.approx
      approx_smooth := w.approx_smooth
      approx_hasCompactSupport := w.approx_hasCompactSupport
      approx_support_subset := fun k => (w.approx_support_subset k).trans hUD
      tendsto_approx := hval
      tendsto_approx_grad := hgrad }
  apply PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.of_tendsto_eLpNorm p hv hg
  · intro k
    exact ((w.approx_smooth k).continuous.memLp_of_hasCompactSupport
      (w.approx_hasCompactSupport k)).restrict D
  · intro k i
    exact ((((w.approx_smooth k).continuous_fderiv (by norm_num)).clm_apply
      continuous_const).memLp_of_hasCompactSupport
      ((w.approx_hasCompactSupport k).fderiv_apply (𝕜 := ℝ) (PParabolic.FunctionSpaces.Internal.basisVec i))).restrict D
  · intro k
    apply PParabolic.FunctionSpaces.Internal.CompactSobolev.weakGradient_mono (Set.subset_univ D)
    intro i
    exact PParabolic.FunctionSpaces.Internal.HasWeakPartialDerivOn.of_contDiff_univ
      ((w.approx_smooth k).of_le (by norm_num))
  · exact hval
  · exact hgrad

private theorem exists_zeroExtension (hUD : U ⊆ D)
    (v : PParabolic.FunctionSpaces.DirichletSpace hn p hoU hbU) :
    ∃ z : PParabolic.FunctionSpaces.DirichletSpace hn p hoD hbD,
      (z.scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        U.indicator (v.scalarLp : PParabolic.Space n → ℝ) ∧
      (z.gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        U.indicator (v.gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) := by
  have hv : MemLp (U.indicator (v.scalarLp : PParabolic.Space n → ℝ)) p.q (PParabolic.FunctionSpaces.spatialMeasure D) :=
    ((memLp_indicator_iff_restrict hoU.measurableSet.nullMeasurableSet).2 (Lp.memLp v.scalarLp)).restrict D
  have hg : MemLp (U.indicator (v.gradientLp : PParabolic.Space n → PParabolic.HilbertVec n)) p.q
      (PParabolic.FunctionSpaces.spatialMeasure D) :=
    ((memLp_indicator_iff_restrict hoU.measurableSet.nullMeasurableSet).2 (Lp.memLp v.gradientLp)).restrict D
  let pair : PParabolic.FunctionSpaces.SobolevLpPair p D := WithLp.toLp p.q (hv.toLp _, hg.toLp _)
  have hpair : PParabolic.FunctionSpaces.Internal.IsZeroTracePair p D pair := by
    obtain ⟨w, hwv, hwg⟩ := v.toClass.property
    refine ⟨PParabolic.FunctionSpaces.DirichletSpace.zeroExtensionWitness (hoU := hoU) hUD w,
      hv.coeFn_toLp.trans (PParabolic.FunctionSpaces.DirichletSpace.zeroExtension_indicator_ae (hoU := hoU) hwv), ?_⟩
    apply hg.coeFn_toLp.trans
    filter_upwards [PParabolic.FunctionSpaces.DirichletSpace.zeroExtension_indicator_ae (hoU := hoU) hwg] with x hx
    change U.indicator (v.gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) x = _ at hx ⊢
    rw [hx]
    by_cases hxU : x ∈ U
    · simp only [indicator_of_mem hxU, PParabolic.FunctionSpaces.DirichletSpace.zeroExtensionWitness]
    · simp only [indicator_of_notMem hxU, PParabolic.FunctionSpaces.DirichletSpace.zeroExtensionWitness]
      rfl
  exact ⟨PParabolic.FunctionSpaces.DirichletSpace.fromClass ⟨pair, hpair⟩, hv.coeFn_toLp, hg.coeFn_toLp⟩

/-- The scalar indicator already determines the genuine outer Dirichlet
state, hence the full scalar/gradient characterization has a unique solution. -/
theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.existsUnique_zeroExtension (hUD : U ⊆ D)
    (v : PParabolic.FunctionSpaces.DirichletSpace hn p hoU hbU) :
    ∃! z : PParabolic.FunctionSpaces.DirichletSpace hn p hoD hbD,
      (z.scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        U.indicator (v.scalarLp : PParabolic.Space n → ℝ) ∧
      (z.gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        U.indicator (v.gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) := by
  obtain ⟨z, hzv, hzg⟩ := Wiener.DirichletSpace.exists_zeroExtension (hoD := hoD) (hbD := hbD) hUD v
  refine ⟨z, ⟨hzv, hzg⟩, ?_⟩
  intro w hw
  apply PParabolic.FunctionSpaces.DirichletSpace.scalarLp_injective
  exact Lp.ext (hw.1.trans hzv.symm)

def _root_.PParabolic.FunctionSpaces.DirichletSpace.zeroExtensionFun (hUD : U ⊆ D) (v : PParabolic.FunctionSpaces.DirichletSpace hn p hoU hbU) :
    PParabolic.FunctionSpaces.DirichletSpace hn p hoD hbD := (PParabolic.FunctionSpaces.DirichletSpace.existsUnique_zeroExtension hUD v).exists.choose

private theorem zeroExtensionFun_scalarLp_ae (hUD : U ⊆ D)
    (v : PParabolic.FunctionSpaces.DirichletSpace hn p hoU hbU) :
    ((PParabolic.FunctionSpaces.DirichletSpace.zeroExtensionFun (hoD := hoD) (hbD := hbD) hUD v).scalarLp : PParabolic.Space n → ℝ)
      =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] U.indicator (v.scalarLp : PParabolic.Space n → ℝ) :=
  (PParabolic.FunctionSpaces.DirichletSpace.existsUnique_zeroExtension hUD v).exists.choose_spec.1

private theorem zeroExtensionFun_gradientLp_ae (hUD : U ⊆ D)
    (v : PParabolic.FunctionSpaces.DirichletSpace hn p hoU hbU) :
    ((PParabolic.FunctionSpaces.DirichletSpace.zeroExtensionFun (hoD := hoD) (hbD := hbD) hUD v).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n)
      =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] U.indicator (v.gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) :=
  (PParabolic.FunctionSpaces.DirichletSpace.existsUnique_zeroExtension hUD v).exists.choose_spec.2

private theorem norm_zeroExtensionFun (hUD : U ⊆ D)
    (v : PParabolic.FunctionSpaces.DirichletSpace hn p hoU hbU) :
    ‖PParabolic.FunctionSpaces.DirichletSpace.zeroExtensionFun (hoD := hoD) (hbD := hbD) hUD v‖ = ‖v‖ := by
  rw [PParabolic.FunctionSpaces.DirichletSpace.norm_eq_gradient, PParabolic.FunctionSpaces.DirichletSpace.norm_eq_gradient, Lp.norm_def, Lp.norm_def,
    eLpNorm_congr_ae (zeroExtensionFun_gradientLp_ae hUD v),
    PParabolic.FunctionSpaces.DirichletSpace.zeroExtension_eLpNorm_indicator (hoU := hoU) hUD]

/-- Continuous linear zero extension of the genuine Dirichlet class to a
larger domain. No extension witness is assumed. -/
def _root_.PParabolic.FunctionSpaces.DirichletSpace.zeroExtension (hUD : U ⊆ D) :
    PParabolic.FunctionSpaces.DirichletSpace hn p hoU hbU →L[ℝ] PParabolic.FunctionSpaces.DirichletSpace hn p hoD hbD :=
  LinearMap.mkContinuous
    { toFun := PParabolic.FunctionSpaces.DirichletSpace.zeroExtensionFun hUD
      map_add' v w := by
        apply PParabolic.FunctionSpaces.DirichletSpace.scalarLp_injective
        apply Lp.ext
        filter_upwards [Wiener.DirichletSpace.zeroExtensionFun_scalarLp_ae (hoD := hoD) (hbD := hbD) hUD (v+w),
          Wiener.DirichletSpace.zeroExtensionFun_scalarLp_ae (hoD := hoD) (hbD := hbD) hUD v,
          Wiener.DirichletSpace.zeroExtensionFun_scalarLp_ae (hoD := hoD) (hbD := hbD) hUD w,
          Lp.coeFn_add (PParabolic.FunctionSpaces.DirichletSpace.zeroExtensionFun (hoD := hoD) (hbD := hbD) hUD v).scalarLp
            (PParabolic.FunctionSpaces.DirichletSpace.zeroExtensionFun (hoD := hoD) (hbD := hbD) hUD w).scalarLp,
          PParabolic.FunctionSpaces.DirichletSpace.zeroExtension_indicator_ae (hoU := hoU) (Lp.coeFn_add v.scalarLp w.scalarLp)]
          with x hsum hv hw hadd hvw
        simp only [PParabolic.FunctionSpaces.DirichletSpace.scalarLp_add] at hsum ⊢
        rw [hsum, hadd, Pi.add_apply, hv, hw, hvw]
        exact congrFun (Set.indicator_add U _ _) x
      map_smul' r v := by
        apply PParabolic.FunctionSpaces.DirichletSpace.scalarLp_injective
        apply Lp.ext
        filter_upwards [Wiener.DirichletSpace.zeroExtensionFun_scalarLp_ae (hoD := hoD) (hbD := hbD) hUD (r • v),
          Wiener.DirichletSpace.zeroExtensionFun_scalarLp_ae (hoD := hoD) (hbD := hbD) hUD v,
          Lp.coeFn_smul r (PParabolic.FunctionSpaces.DirichletSpace.zeroExtensionFun (hoD := hoD) (hbD := hbD) hUD v).scalarLp,
          PParabolic.FunctionSpaces.DirichletSpace.zeroExtension_indicator_ae (hoU := hoU) (Lp.coeFn_smul r v.scalarLp)] with x hrv hv hr hsv
        simp only [RingHom.id_apply, PParabolic.FunctionSpaces.DirichletSpace.scalarLp_smul] at hrv ⊢
        rw [hrv, hr, Pi.smul_apply, hv, hsv]
        exact Set.indicator_const_smul_apply U r (v.scalarLp : PParabolic.Space n → ℝ) x }
    1 (fun v => by
      change ‖PParabolic.FunctionSpaces.DirichletSpace.zeroExtensionFun hUD v‖ ≤ 1 * ‖v‖
      rw [Wiener.DirichletSpace.norm_zeroExtensionFun, one_mul])

/-- Exact scalar AE identity on the larger domain. -/
theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.zeroExtension_scalarLp_ae (hUD : U ⊆ D)
    (v : PParabolic.FunctionSpaces.DirichletSpace hn p hoU hbU) :
    ((PParabolic.FunctionSpaces.DirichletSpace.zeroExtension (hoD := hoD) (hbD := hbD) hUD v).scalarLp : PParabolic.Space n → ℝ)
      =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] U.indicator (v.scalarLp : PParabolic.Space n → ℝ) :=
  Wiener.DirichletSpace.zeroExtensionFun_scalarLp_ae hUD v

/-- Exact physical-gradient AE identity on the larger domain. -/
theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.zeroExtension_gradientLp_ae (hUD : U ⊆ D)
    (v : PParabolic.FunctionSpaces.DirichletSpace hn p hoU hbU) :
    ((PParabolic.FunctionSpaces.DirichletSpace.zeroExtension (hoD := hoD) (hbD := hbD) hUD v).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n)
      =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] U.indicator (v.gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) :=
  Wiener.DirichletSpace.zeroExtensionFun_gradientLp_ae hUD v

/-- Zero extension preserves the source gradient norm. -/
theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.norm_zeroExtension (hUD : U ⊆ D)
    (v : PParabolic.FunctionSpaces.DirichletSpace hn p hoU hbU) :
    ‖PParabolic.FunctionSpaces.DirichletSpace.zeroExtension (hoD := hoD) (hbD := hbD) hUD v‖ = ‖v‖ :=
  Wiener.DirichletSpace.norm_zeroExtensionFun hUD v

/-- The actual H value is the zero extension of the original H value. -/
theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.zeroExtension_toValueLp_ae (hUD : U ⊆ D)
    (hp : PParabolic.IsEnergyExponent n p)
    (v : PParabolic.FunctionSpaces.DirichletSpace hn p hoU hbU) :
    ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (PParabolic.FunctionSpaces.DirichletSpace.zeroExtension (hoD := hoD) (hbD := hbD) hUD v)) hp) : PParabolic.Space n → ℝ)
      =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] U.indicator ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp) : PParabolic.Space n → ℝ) :=
  ((PParabolic.FunctionSpaces.DirichletSpace.zeroExtension hUD v).toValueLp_ae hp).trans
    ((PParabolic.FunctionSpaces.DirichletSpace.zeroExtension_scalarLp_ae hUD v).trans
      (PParabolic.FunctionSpaces.DirichletSpace.zeroExtension_indicator_ae (hoU := hoU) (v.toValueLp_ae hp).symm))

/-- Complete scalar/physical-gradient characterization of the extension;
it is independent of the representative used in its construction. -/
theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.zeroExtension_eq_iff (hUD : U ⊆ D)
    (v : PParabolic.FunctionSpaces.DirichletSpace hn p hoU hbU) (z : PParabolic.FunctionSpaces.DirichletSpace hn p hoD hbD) :
    z = PParabolic.FunctionSpaces.DirichletSpace.zeroExtension hUD v ↔
      (z.scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        U.indicator (v.scalarLp : PParabolic.Space n → ℝ) ∧
      (z.gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        U.indicator (v.gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) := by
  constructor
  · intro hz
    subst z
    exact ⟨PParabolic.FunctionSpaces.DirichletSpace.zeroExtension_scalarLp_ae hUD v, PParabolic.FunctionSpaces.DirichletSpace.zeroExtension_gradientLp_ae hUD v⟩
  · intro hz
    apply PParabolic.FunctionSpaces.DirichletSpace.scalarLp_injective
    exact Lp.ext (hz.1.trans (PParabolic.FunctionSpaces.DirichletSpace.zeroExtension_scalarLp_ae hUD v).symm)


end Wiener.DirichletSpace
end
