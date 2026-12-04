/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
public import PParabolic.FunctionSpaces.Sobolev.Energy.SourceSpaces
public import PParabolic.FunctionSpaces.Sobolev.SupportedSmoothClasses
public import PParabolic.FunctionSpaces.Lp.SmoothL2Density
public import PParabolic.FunctionSpaces.Sobolev.SobolevFoundations.Banach
public import PParabolic.FunctionSpaces.GelfandTriple.AbstractEnergy.CanonicalDual
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.MeasureTheory.Function.L2Space
import PParabolic.Analysis.BidualTransfer
import PParabolic.FunctionSpaces.Lp.FiniteTargetLpReflexivity
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
namespace Wiener
end Wiener


/-! The mixed Sobolev and Hilbert graph used in the product bidual argument. -/
@[expose] public section
open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace Wiener

def _root_.PParabolic.MixedGraph {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    Submodule ℝ (WithLp 1 (PParabolic.FunctionSpaces.ZeroTraceClass p hD × PParabolic.FunctionSpaces.ValueLp D)) where
  carrier := fun x => (x.fst.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] x.snd
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D),
      Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx hy
    change (0 : Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)) x = (0 : PParabolic.FunctionSpaces.ValueLp D) x
    rw [hx, hy]
  add_mem' := by
    intro x y hx hy
    filter_upwards [hx, hy, Lp.coeFn_add x.fst.val.fst y.fst.val.fst,
      Lp.coeFn_add x.snd y.snd] with t hxt hyt hp h2
    change (x.fst.val.fst + y.fst.val.fst) t = (x.snd + y.snd) t
    rw [hp, h2, Pi.add_apply, Pi.add_apply, hxt, hyt]
  smul_mem' := by
    intro c x hx
    filter_upwards [hx, Lp.coeFn_smul c x.fst.val.fst, Lp.coeFn_smul c x.snd] with t ht hp h2
    change (c • x.fst.val.fst) t = (c • x.snd) t
    rw [hp, h2, Pi.smul_apply, Pi.smul_apply, ht]

theorem _root_.PParabolic.FunctionSpaces.Internal.sourceMixedGraph_isClosed {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) :
    IsClosed (PParabolic.MixedGraph p hD : Set (WithLp 1 (PParabolic.FunctionSpaces.ZeroTraceClass p hD × PParabolic.FunctionSpaces.ValueLp D))) := by
  apply IsSeqClosed.isClosed
  intro xs x hx hlim
  have hz : Tendsto (fun k => (xs k).fst) atTop (𝓝 x.fst) :=
    (WithLp.continuous_fst 1 _ _).tendsto x |>.comp hlim
  have hv : Tendsto (fun k => (xs k).snd) atTop (𝓝 x.snd) :=
    (WithLp.continuous_snd 1 _ _).tendsto x |>.comp hlim
  have hzp : Tendsto (fun k => (xs k).fst.val.fst) atTop (𝓝 x.fst.val.fst) :=
    ((WithLp.continuous_fst p.q _ _).comp continuous_subtype_val).tendsto x.fst |>.comp hz
  have hcommon (k : ℕ) : ((xs k).fst.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (xs k).snd := hx k
  have hpn := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun k => (xs k).fst.val.fst) x.fst.val.fst).1 hzp
  have h2n := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun k => (xs k).snd) x.snd).1 hv
  have h2n' : Tendsto (fun k => eLpNorm (fun t => (xs k).fst.val.fst t - x.snd t) 2 (PParabolic.FunctionSpaces.spatialMeasure D)) atTop (𝓝 0) := by
    apply h2n.congr
    intro k
    exact eLpNorm_congr_ae ((hcommon k).symm.sub EventuallyEq.rfl)
  have hm2 (k : ℕ) : AEStronglyMeasurable (fun t => (xs k).fst.val.fst t) (PParabolic.FunctionSpaces.spatialMeasure D) :=
    (Lp.aestronglyMeasurable (xs k).snd).congr (hcommon k).symm
  exact tendstoInMeasure_ae_unique
    (tendstoInMeasure_of_tendsto_eLpNorm (by exact (zero_lt_one.trans_le (inferInstance : Fact (1 ≤ p.q)).out).ne')
      (fun k => Lp.aestronglyMeasurable (xs k).fst.val.fst)
      (Lp.aestronglyMeasurable x.fst.val.fst) hpn)
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      hm2 (Lp.aestronglyMeasurable x.snd) h2n')

/-- The source norm is inherited literally from the sum product. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.sourceMixedGraph_norm {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (v : PParabolic.MixedGraph p hD) :
    ‖v‖ = ‖v.val.fst‖ + ‖v.val.snd‖ := WithLp.prod_norm_eq_of_L1 v.val

/-- The common-value source pair defines the same value and gradient as the Euler class. -/
def _root_.PParabolic.FunctionSpaces.Internal.sourceMixedGraphToEnergy {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (v : PParabolic.MixedGraph p hD) : PParabolic.FunctionSpaces.EnergySpace p D :=
  ⟨(v.val.fst.val.snd, v.val.snd), by
    obtain ⟨w, hwv, hwg⟩ := v.val.fst.property
    have h : (v.val.fst.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] v.val.snd := v.property
    exact ⟨w, h.symm.trans hwv, hwg⟩⟩

def _root_.PParabolic.FunctionSpaces.Internal.energyToSourceMixedGraph {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (v : PParabolic.FunctionSpaces.EnergySpace p D) : PParabolic.MixedGraph p hD :=
  ⟨WithLp.toLp 1 (v.toZeroTraceClass p hD, v.value), v.toZeroTraceClass_value_ae p hD⟩

def _root_.PParabolic.FunctionSpaces.Internal.sourceMixedGraphEnergyEquiv {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : PParabolic.MixedGraph p hD ≃ PParabolic.FunctionSpaces.EnergySpace p D where
  toFun := PParabolic.FunctionSpaces.Internal.sourceMixedGraphToEnergy p hD
  invFun := PParabolic.FunctionSpaces.Internal.energyToSourceMixedGraph p hD
  left_inv := by
    intro v
    apply Subtype.ext
    apply WithLp.ofLp_injective 1
    apply Prod.ext
    · apply PParabolic.FunctionSpaces.ZeroTraceClass.value_injective p hD
      apply Lp.ext
      have h : (v.val.fst.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] v.val.snd := v.property
      exact (PParabolic.FunctionSpaces.EnergySpace.toZeroTraceClass_value_ae p hD (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToEnergy p hD v)).trans h.symm
    · rfl
  right_inv := by
    intro v
    apply PParabolic.FunctionSpaces.EnergySpace.ext
    · rfl
    · rfl

def _root_.PParabolic.FunctionSpaces.Internal.sourceMixedInclusion {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : PParabolic.MixedGraph p hD →L[ℝ] PParabolic.FunctionSpaces.ValueLp D :=
  (WithLp.sndL 1 ℝ (PParabolic.FunctionSpaces.ZeroTraceClass p hD) (PParabolic.FunctionSpaces.ValueLp D)).comp (PParabolic.MixedGraph p hD).subtypeL

theorem _root_.PParabolic.FunctionSpaces.Internal.sourceMixedInclusion_injective {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : Function.Injective (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD) := by
  intro v w h
  apply (PParabolic.FunctionSpaces.Internal.sourceMixedGraphEnergyEquiv p hD).injective
  exact PParabolic.FunctionSpaces.EnergySpace.value_injective hD h

theorem _root_.PParabolic.FunctionSpaces.Internal.sourceMixedInclusion_dense {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) : DenseRange (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD) := by
  have hd := PParabolic.FunctionSpaces.Internal.dense_smoothCompactSupport_valueLp_tsupport_subset hD
    (hDb.measure_lt_top (μ := volume)).ne
  apply hd.mono
  intro f hf
  obtain ⟨g, hg, hfg, hs, hc, hsup⟩ := hf
  obtain ⟨w, hwv, _hwg⟩ := PParabolic.FunctionSpaces.Internal.supportedSmoothPair_mem_zeroTraceGraph p hD g hs hc hsup
  have hwg : w.toW1pFunction.toFun =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] g := by
    exact hwv.symm.trans ((hs.continuous.memLp_of_hasCompactSupport hc).restrict D).coeFn_toLp
  have hw2 : MemLp w.toW1pFunction.toFun 2 (PParabolic.FunctionSpaces.spatialMeasure D) := hg.ae_eq hwg.symm
  let u : PParabolic.FunctionSpaces.EnergySpace p D := PParabolic.FunctionSpaces.EnergySpace.ofWitness p w hw2
  refine ⟨PParabolic.FunctionSpaces.Internal.energyToSourceMixedGraph p hD u, ?_⟩
  change u.value = f
  rw [hfg]
  apply Lp.ext
  exact ((PParabolic.FunctionSpaces.EnergySpace.value_ofWitness p w hw2).trans hwg).trans hg.coeFn_toLp.symm


end Wiener
end
