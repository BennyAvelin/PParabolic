/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.FunctionSpaces.Lp.SmoothL2Density
public import PParabolic.FunctionSpaces.Sobolev.SupportedSmoothClasses
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletBanach

import PParabolic.FunctionSpaces.Sobolev.LpCoordinates
import Mathlib.Topology.Sequences


/-! Density of the actual Dirichlet value map and H approximation for every L² datum. -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

noncomputable section

namespace Wiener.DirichletSpace

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D}

/-- The actual zero-trace class of a smooth function supported inside D. -/
def _root_.PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth (φ : PParabolic.Space n → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ D) : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb :=
  PParabolic.FunctionSpaces.DirichletSpace.fromClass ⟨PParabolic.FunctionSpaces.Internal.supportedSmoothPair p D φ hφ hc,
    PParabolic.FunctionSpaces.Internal.supportedSmoothPair_mem_zeroTraceGraph p ho φ hφ hc hs⟩

/-- The H projection of a supported smooth state is its literal L² AE class. -/
theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.toValueContinuousLinearMap_ofSupportedSmooth
    (hp : PParabolic.IsEnergyExponent n p)
    (φ : PParabolic.Space n → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ D)
    (hφL2 : MemLp φ 2 (PParabolic.FunctionSpaces.spatialMeasure D)) :
    PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap hp
      (PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth (hn := hn) (p := p) (ho := ho) (hb := hb) φ hφ hc hs) =
      hφL2.toLp φ := by
  apply Lp.ext
  have hsLp :
      ((PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth (hn := hn) (p := p) (ho := ho) (hb := hb) φ hφ hc hs).scalarLp :
        PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] φ :=
    ((hφ.continuous.memLp_of_hasCompactSupport hc).restrict D).coeFn_toLp
  exact (PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hp _).trans (hsLp.trans hφL2.coeFn_toLp.symm)

/-- The actual continuous Dirichlet-to-H value map has dense range on every open bounded D. -/
theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.denseRange_toValueContinuousLinearMap
    (hp : PParabolic.IsEnergyExponent n p) :
    DenseRange (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap (hn := hn) (ho := ho) (hb := hb) hp) := by
  refine (PParabolic.FunctionSpaces.Internal.dense_smoothCompactSupport_valueLp_tsupport_subset ho
    (hb.measure_lt_top (μ := volume)).ne).mono ?_
  rintro f ⟨φ, hφL2, rfl, hφ, hc, hs⟩
  exact ⟨PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth φ hφ hc hs,
    PParabolic.FunctionSpaces.DirichletSpace.toValueContinuousLinearMap_ofSupportedSmooth hp φ hφ hc hs hφL2⟩

/-- Every H datum is the H limit of values of actual V states. -/
theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.exists_seq_tendsto_toValueContinuousLinearMap
    (hp : PParabolic.IsEnergyExponent n p) (q : PParabolic.FunctionSpaces.ValueLp D) :
    ∃ u : ℕ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      Tendsto (fun k => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap hp (u k)) atTop (𝓝 q) := by
  obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.mp
    (PParabolic.FunctionSpaces.DirichletSpace.denseRange_toValueContinuousLinearMap (hn := hn) (ho := ho) (hb := hb) hp q)
  choose u hu using hv
  exact ⟨u, by simpa only [hu] using hlim⟩

end Wiener.DirichletSpace
end

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology
variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent}
  {D : Set (PParabolic.Space n)} {ho : IsOpen D} {hb : Bornology.IsBounded D}

noncomputable section

namespace PParabolic.FunctionSpaces.DirichletSpace

theorem gradientLp_ofSupportedSmooth
    (φ : PParabolic.Space n → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ D) :
    PParabolic.FunctionSpaces.DirichletSpace.gradientLp
      (PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
        (hn := hn) (p := p) (ho := ho) (hb := hb) φ hφ hc hs) =
      (PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p hφ hc).toLp
        (PParabolic.FunctionSpaces.smoothSpatialGradient φ) := by
  simp [PParabolic.FunctionSpaces.DirichletSpace.gradientLp,
    PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth,
    PParabolic.FunctionSpaces.DirichletSpace.fromClass,
    PParabolic.FunctionSpaces.Internal.supportedSmoothPair]

theorem ofSupportedSmooth_smul
    (c : ℝ) (φ : PParabolic.Space n → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ D) :
    PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
        (hn := hn) (p := p) (ho := ho) (hb := hb) (fun x => c * φ x)
        (hφ.const_smul c)
        (hc.mono' (fun ⦃x⦄ hx => subset_tsupport φ (Function.mem_support.mpr (right_ne_zero_of_mul (Function.mem_support.mp hx)))))
        ((tsupport_mul_subset_right (f := fun _ : PParabolic.Space n => c)
          (g := φ)).trans hs) =
      c • PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
        (hn := hn) (p := p) (ho := ho) (hb := hb) φ hφ hc hs := by
  apply PParabolic.FunctionSpaces.DirichletSpace.gradientLp_injective
  change PParabolic.FunctionSpaces.DirichletSpace.gradientLp
      (PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
        (hn := hn) (p := p) (ho := ho) (hb := hb) (fun x => c * φ x)
        (by simpa only [smul_eq_mul] using hφ.const_smul c)
        (hc.mono' (by
          intro x hx
          apply subset_tsupport φ
          apply Function.mem_support.mpr
          exact right_ne_zero_of_mul (Function.mem_support.mp hx)))
        ((tsupport_mul_subset_right (f := fun _ : PParabolic.Space n => c)
          (g := φ)).trans hs)) =
      PParabolic.FunctionSpaces.DirichletSpace.gradientLp
        (c • PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
          (hn := hn) (p := p) (ho := ho) (hb := hb) φ hφ hc hs)
  rw [PParabolic.FunctionSpaces.DirichletSpace.gradientLp_smul,
    gradientLp_ofSupportedSmooth, gradientLp_ofSupportedSmooth]
  let hbase := PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient
    (D := D) p hφ hc
  let hscaled := PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient
    (D := D) p (by simpa only [smul_eq_mul] using hφ.const_smul c)
    (hc.mono' (by
      intro x hx
      apply subset_tsupport φ
      apply Function.mem_support.mpr
      exact right_ne_zero_of_mul (Function.mem_support.mp hx)))
  have hgrad : PParabolic.FunctionSpaces.smoothSpatialGradient (fun x => c * φ x) =
      fun x => c • PParabolic.FunctionSpaces.smoothSpatialGradient φ x := by
    funext x
    apply PiLp.ext
    intro i
    change (fderiv ℝ (c • φ) x)
        (PParabolic.FunctionSpaces.Internal.basisVec i) = _
    rw [fderiv_const_smul (hφ.differentiable (by simp) x)]
    simp [PParabolic.FunctionSpaces.smoothSpatialGradient,
      PParabolic.HilbertVec.ofVec, smul_eq_mul]
  apply Lp.ext
  filter_upwards [hscaled.coeFn_toLp, hbase.coeFn_toLp,
    Lp.coeFn_smul c (hbase.toLp (PParabolic.FunctionSpaces.smoothSpatialGradient φ))]
    with x hscaled' hbase' hsmul
  rw [hscaled', hsmul]
  calc
    PParabolic.FunctionSpaces.smoothSpatialGradient (fun y => c * φ y) x =
        c • PParabolic.FunctionSpaces.smoothSpatialGradient φ x := congrFun hgrad x
    _ = c • (hbase.toLp (PParabolic.FunctionSpaces.smoothSpatialGradient φ) :
        PParabolic.Space n → PParabolic.HilbertVec n) x := congrArg (fun z => c • z) hbase'.symm

theorem smoothSpatialGradient_add
    (φ ψ : PParabolic.Space n → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    PParabolic.FunctionSpaces.smoothSpatialGradient (φ + ψ) =
      PParabolic.FunctionSpaces.smoothSpatialGradient φ +
        PParabolic.FunctionSpaces.smoothSpatialGradient ψ := by
  funext x
  apply PiLp.ext
  intro i
  change (fderiv ℝ (φ + ψ) x) (PParabolic.FunctionSpaces.Internal.basisVec i) = _
  rw [fderiv_add (hφ.differentiable (by simp) x) (hψ.differentiable (by simp) x)]
  simp [PParabolic.FunctionSpaces.smoothSpatialGradient,
    PParabolic.HilbertVec.ofVec]

theorem smoothGradientLp_add
    (φ ψ : PParabolic.Space n → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hc : HasCompactSupport φ) (hd : HasCompactSupport ψ) :
    (PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient
      (D := D) p (hφ.add hψ) (hc.add hd)).toLp
        (PParabolic.FunctionSpaces.smoothSpatialGradient (φ + ψ)) =
      (PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient
        (D := D) p hφ hc).toLp (PParabolic.FunctionSpaces.smoothSpatialGradient φ) +
      (PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient
        (D := D) p hψ hd).toLp (PParabolic.FunctionSpaces.smoothSpatialGradient ψ) := by
  let hsum := PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient
    (D := D) p (hφ.add hψ) (hc.add hd)
  let hφ' := PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient
    (D := D) p hφ hc
  let hψ' := PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient
    (D := D) p hψ hd
  change hsum.toLp (PParabolic.FunctionSpaces.smoothSpatialGradient (φ + ψ)) =
    hφ'.toLp (PParabolic.FunctionSpaces.smoothSpatialGradient φ) +
      hψ'.toLp (PParabolic.FunctionSpaces.smoothSpatialGradient ψ)
  apply Lp.ext
  filter_upwards [hsum.coeFn_toLp, hφ'.coeFn_toLp, hψ'.coeFn_toLp,
    Lp.coeFn_add (hφ'.toLp (PParabolic.FunctionSpaces.smoothSpatialGradient φ))
      (hψ'.toLp (PParabolic.FunctionSpaces.smoothSpatialGradient ψ))]
    with x hsum' hφ'' hψ'' hadd
  calc
    (hsum.toLp (PParabolic.FunctionSpaces.smoothSpatialGradient (φ + ψ)) :
        PParabolic.Space n → PParabolic.HilbertVec n) x =
      PParabolic.FunctionSpaces.smoothSpatialGradient (φ + ψ) x := hsum'
    _ = PParabolic.FunctionSpaces.smoothSpatialGradient φ x +
        PParabolic.FunctionSpaces.smoothSpatialGradient ψ x :=
      congrFun (smoothSpatialGradient_add φ ψ hφ hψ) x
    _ = (hφ'.toLp (PParabolic.FunctionSpaces.smoothSpatialGradient φ) :
          PParabolic.Space n → PParabolic.HilbertVec n) x +
        (hψ'.toLp (PParabolic.FunctionSpaces.smoothSpatialGradient ψ) :
          PParabolic.Space n → PParabolic.HilbertVec n) x := by
      rw [hφ''.symm, hψ''.symm]
    _ = (hφ'.toLp (PParabolic.FunctionSpaces.smoothSpatialGradient φ) +
          hψ'.toLp (PParabolic.FunctionSpaces.smoothSpatialGradient ψ)) x := hadd.symm

theorem ofSupportedSmooth_add
    (φ ψ : PParabolic.Space n → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hc : HasCompactSupport φ) (hd : HasCompactSupport ψ)
    (hs : tsupport φ ⊆ D) (ht : tsupport ψ ⊆ D) :
    PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
        (hn := hn) (p := p) (ho := ho) (hb := hb) (φ + ψ)
        (hφ.add hψ) (hc.add hd)
        ((tsupport_add φ ψ).trans (Set.union_subset hs ht)) =
      PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
        (hn := hn) (p := p) (ho := ho) (hb := hb) φ hφ hc hs +
      PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
        (hn := hn) (p := p) (ho := ho) (hb := hb) ψ hψ hd ht := by
  apply PParabolic.FunctionSpaces.DirichletSpace.gradientLp_injective
  rw [PParabolic.FunctionSpaces.DirichletSpace.gradientLp_add,
    gradientLp_ofSupportedSmooth (φ + ψ) (hφ.add hψ) (hc.add hd)
      ((tsupport_add φ ψ).trans (Set.union_subset hs ht)),
    gradientLp_ofSupportedSmooth φ hφ hc hs,
    gradientLp_ofSupportedSmooth ψ hψ hd ht,
    smoothGradientLp_add φ ψ hφ hψ hc hd]

/-- The spatial supported-smooth
classes are dense in the exact gradient norm. The approximation keeps the actual
`W10pFunction` witness and uses its raw gradient convergence, without changing to
the value-plus-gradient product norm. -/
theorem dense_supportedSmooth :
    Dense {u : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb |
      ∃ (φ : PParabolic.Space n → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
        (hc : HasCompactSupport φ),
        ∃ hs : tsupport φ ⊆ D,
          u = PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth φ hφ hc hs} := by
  classical
  intro u
  rw [mem_closure_iff_seq_limit]
  obtain ⟨w, hwval, hwgrad⟩ := u.toClass.property
  let φ : ℕ → PParabolic.Space n → ℝ := w.approx
  let v : ℕ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb := fun k =>
    PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth (φ k)
      (w.approx_smooth k) (w.approx_hasCompactSupport k) (w.approx_support_subset k)
  let G := PParabolic.FunctionSpaces.DirichletSpace.gradientLinearIsometry
    (hn := hn) (p := p) (ho := ho) (hb := hb)
  let gk := fun k => G (v k)
  let g := G u
  have hgrad : (g : PParabolic.FunctionSpaces.GradientLp p D) =ᵐ[volume.restrict D]
      fun x => PParabolic.HilbertVec.ofVec (w.toW1pFunction.grad x) := by
    change (fun x => u.toClass.val.snd x) =ᵐ[volume.restrict D] _
    exact hwgrad
  have hgk (k : ℕ) :
      gk k = ((PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p
        (w.approx_smooth k) (w.approx_hasCompactSupport k)).toLp
          (PParabolic.FunctionSpaces.smoothSpatialGradient (φ k))) := by
    simp [gk, G, v, φ, PParabolic.FunctionSpaces.DirichletSpace.gradientLinearIsometry_apply,
      PParabolic.FunctionSpaces.DirichletSpace.gradientLp,
      PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth,
      PParabolic.FunctionSpaces.DirichletSpace.fromClass,
      PParabolic.FunctionSpaces.Internal.supportedSmoothPair]
  have hgk_ae (k : ℕ) : (gk k : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict D]
      PParabolic.FunctionSpaces.smoothSpatialGradient (φ k) := by
    rw [hgk]
    exact (PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p
      (w.approx_smooth k) (w.approx_hasCompactSupport k)).coeFn_toLp
  have hcoord : ∀ i : Fin n,
      Tendsto (fun k => eLpNorm (fun x => gk k x i - g x i) p.q (volume.restrict D))
        atTop (𝓝 0) := by
    intro i
    apply (w.tendsto_approx_grad i).congr
    intro k
    apply eLpNorm_congr_ae
    filter_upwards [hgk_ae k, hgrad] with x hx hx'
    rw [hx, hx']
    simp [PParabolic.FunctionSpaces.smoothSpatialGradient,
      PParabolic.HilbertVec.ofVec, PiLp.toLp_apply, φ]
  have hvec : Tendsto (fun k => eLpNorm (fun x => gk k x - g x) p.q
      (volume.restrict D)) atTop (𝓝 0) :=
    PParabolic.FunctionSpaces.Internal.tendsto_eLpNorm_hilbertVec_of_coordinates p
      (fun k => ((Lp.memLp (gk k)).sub (Lp.memLp g)).aestronglyMeasurable) hcoord
  have hgktendsto : Tendsto gk atTop (𝓝 g) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm' gk g).2 hvec
  refine ⟨v, ?_, ?_⟩
  · intro k
    exact ⟨φ k, w.approx_smooth k, w.approx_hasCompactSupport k,
      w.approx_support_subset k, rfl⟩
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hnorm := (tendsto_iff_norm_sub_tendsto_zero.mp hgktendsto)
    convert hnorm using 1
    funext k
    change ‖v k - u‖ = ‖G (v k) - G u‖
    rw [← G.map_sub, G.norm_map]

end PParabolic.FunctionSpaces.DirichletSpace

end
