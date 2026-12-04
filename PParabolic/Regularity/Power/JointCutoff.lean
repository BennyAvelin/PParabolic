/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Power.PowerFamily
public import PParabolic.Regularity.Power.RangeRhs
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Power
end Wiener.LocalEnergy.Power


/-! Actual joint-cutoff derivative adapters. Smoothness on an ambient spatial
open time slab produces the regular compact-parameter cutoff family. -/

public section
noncomputable section

open Set
open scoped Topology BoundedContinuousFunction

namespace Wiener.LocalEnergy.Power

/-- The classical spatial gradient of a slice is exactly the physical joint
spatial derivative. Neither is supplied as an independent witness. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Power.smoothSpatialGradient_slice {n : ℕ} {phi : PParabolic.Space n × ℝ → ℝ}
    {y : PParabolic.Space n × ℝ} (hphi : DifferentiableAt ℝ phi y) :
    PParabolic.FunctionSpaces.smoothSpatialGradient (fun x => phi (x,y.2)) y.1 = PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y := by
  have hpair : HasFDerivAt (fun x : PParabolic.Space n => (x,y.2))
      ((ContinuousLinearMap.id ℝ (PParabolic.Space n)).prod (0 : PParabolic.Space n →L[ℝ] ℝ)) y.1 :=
    (hasFDerivAt_id y.1).prodMk (hasFDerivAt_const y.2 y.1)
  have hd := hphi.hasFDerivAt.comp y.1 hpair
  apply PiLp.ext
  intro i
  change fderiv ℝ (fun x => phi (x,y.2)) y.1 (PParabolic.FunctionSpaces.Internal.basisVec i) =
    fderiv ℝ phi y (PParabolic.FunctionSpaces.Internal.basisVec i, 0)
  exact congrArg (fun L : PParabolic.Space n →L[ℝ] ℝ => L (PParabolic.FunctionSpaces.Internal.basisVec i)) hd.fderiv

/-- Joint C1 regularity gives continuity of the actual physical derivatives
on any open domain, including ambient-space times an open time interval. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Power.continuousOn_testSpatialGradient {n : ℕ} {phi : PParabolic.Space n × ℝ → ℝ}
    {S : Set (PParabolic.Space n × ℝ)} (hS : IsOpen S) (hphi : ContDiffOn ℝ 1 phi S) :
    ContinuousOn (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi) S := by
  have hfd := hphi.continuousOn_fderiv_of_isOpen hS le_rfl
  have hv : ContinuousOn (fun y => fun i => fderiv ℝ phi y (PParabolic.FunctionSpaces.Internal.basisVec i, 0)) S :=
    continuousOn_pi.mpr (fun _ => hfd.clm_apply continuousOn_const)
  exact (PParabolic.HilbertVec.ofVecL n).continuous.comp_continuousOn hv

/-- Exact continuous BCF families of phi^p and its actual spatial gradient on
an interior compact time slab, from raw smooth phi and proved compact support.
No uniform support is required outside the particular slab. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Power.exists_power_cutoff_family_on_slab {n : ℕ} (p : PParabolic.Exponent)
    {phi : PParabolic.Space n × ℝ → ℝ} {a b d e : ℝ} {K : Set (PParabolic.Space n)}
    (hphi : ContDiffOn ℝ (⊤ : ℕ∞) phi (univ ×ˢ Ioo a b))
    (had : a < d) (heb : e < b) (hK : IsCompact K)
    (hsupport : ∀ t ∈ Icc d e, tsupport (fun x => phi (x,t)) ⊆ K) :
    ∃ (q : PParabolic.FunctionSpaces.Evolution.ClosedTime d e → PParabolic.Space n →ᵇ ℝ)
      (dq : PParabolic.FunctionSpaces.Evolution.ClosedTime d e → PParabolic.Space n →ᵇ PParabolic.HilbertVec n),
      Continuous q ∧ Continuous dq ∧
      ∀ t, (q t : PParabolic.Space n → ℝ) = PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff p (fun x => phi (x,t.val)) ∧
        (dq t : PParabolic.Space n → PParabolic.HilbertVec n) =
          PParabolic.FunctionSpaces.smoothSpatialGradient (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff p (fun x => phi (x,t.val))) := by
  let I := PParabolic.FunctionSpaces.Evolution.ClosedTime d e
  let f : I → PParabolic.Space n → ℝ := fun t x => phi (x,t.val)
  have ht (t : I) : t.val ∈ Ioo a b :=
    ⟨had.trans_le t.property.1, t.property.2.trans_lt heb⟩
  have hS : IsOpen (univ ×ˢ Ioo a b : Set (PParabolic.Space n × ℝ)) := isOpen_univ.prod isOpen_Ioo
  have hfs (t : I) : ContDiff ℝ (⊤ : ℕ∞) (f t) := by
    apply hphi.comp_contDiff (contDiff_id.prodMk contDiff_const)
    intro x
    exact ⟨mem_univ x, ht t⟩
  have hmap : Continuous (fun y : I × PParabolic.Space n => (y.2,y.1.val)) :=
    continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst)
  have hmapS (y : I × PParabolic.Space n) : (y.2,y.1.val) ∈ univ ×ˢ Ioo a b :=
    ⟨mem_univ _, ht _⟩
  have hfc : Continuous (fun y : I × PParabolic.Space n => f y.1 y.2) :=
    hphi.continuousOn.comp_continuous hmap hmapS
  have hgc : Continuous (fun y : I × PParabolic.Space n => PParabolic.FunctionSpaces.smoothSpatialGradient (f y.1) y.2) := by
    have hg := (PParabolic.Regularity.Internal.LocalEnergy.Power.continuousOn_testSpatialGradient hS (hphi.of_le (by simp))).comp_continuous
      hmap hmapS
    apply hg.congr
    intro y
    exact (PParabolic.Regularity.Internal.LocalEnergy.Power.smoothSpatialGradient_slice
      ((hphi.differentiableOn (by simp)).differentiableAt (hS.mem_nhds (hmapS y)))).symm
  exact PParabolic.Regularity.Internal.LocalEnergy.Power.exists_power_cutoff_bcf_family p f hK hfs hfc hgc (fun t => hsupport t.val t.property)

end Wiener.LocalEnergy.Power
