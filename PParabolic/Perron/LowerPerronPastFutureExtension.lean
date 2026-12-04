/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Perron.LowerEnvelopePastTruncation
public import PParabolic.Perron.Comparison.ConstantFutureExtensionTheorem
namespace Wiener
end Wiener
namespace Wiener.PotentialTheory
end Wiener.PotentialTheory

public section
noncomputable section
namespace Wiener.PotentialTheory
open Set Filter Wiener Wiener.Comparison
open scoped Topology

/-- The constant-future extension of each bounded past competitor gives the
source lower-envelope inequality on the past domain. -/
private theorem lower_perron_past_future_extension_ambient {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (Θ : Set (PParabolic.Space n × ℝ)) (hΘne : Θ.Nonempty) (hΘ : IsOpen Θ)
    (hΘbdd : Bornology.IsBounded Θ) (g : PParabolic.Space n × ℝ → ℝ)
    (hg : ContinuousOn g (closure Θ)) :
    let D := PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ
    let fΘ : ContinuousMap (frontier Θ) ℝ :=
      ⟨fun ζ => g ζ.1, (hg.mono frontier_subset_closure).domRestrict⟩
    let fD : ContinuousMap (frontier D) ℝ :=
      ⟨fun ζ => g ζ.1, (hg.mono (frontier_subset_closure.trans
        (closure_mono (show D ⊆ Θ from inter_subset_left)))).domRestrict⟩
    ∃ m M : ℝ,
      (∃ z ∈ closure Θ, g z = m ∧ ∀ y ∈ closure Θ, m ≤ g y) ∧
      (∃ z ∈ closure Θ, g z = M ∧ ∀ y ∈ closure Θ, g y ≤ M) ∧
      (∀ v ∈ PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p D fD,
        (∀ z ∈ D, (m : EReal) ≤ v z ∧ v z ≤ (M : EReal)) →
        PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension Θ v m ∈ PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p Θ fΘ ∧
        ∀ z ∈ D, PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension Θ v m z = v z) ∧
      ∀ z ∈ D, PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p D fD z ≤ PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p Θ fΘ z := by
  classical
  dsimp only
  let D : Set (PParabolic.Space n × ℝ) := PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ
  let fΘ : ContinuousMap (frontier Θ) ℝ :=
    ⟨fun ζ => g ζ.1, (hg.mono frontier_subset_closure).domRestrict⟩
  let fD : ContinuousMap (frontier D) ℝ :=
    ⟨fun ζ => g ζ.1, (hg.mono (frontier_subset_closure.trans
      (closure_mono (show D ⊆ Θ from inter_subset_left)))).domRestrict⟩
  let gC : ContinuousMap (closure Θ) ℝ := ⟨fun z => g z.1, hg.domRestrict⟩
  obtain ⟨m,M,⟨zmin,hminval,hmin⟩,⟨zmax,hmaxval,hmax⟩,
    _hWholeTrunc,_hPastTrunc,_hWholeEnv,hPastEnv⟩ :=
      PParabolic.Perron.Internal.PotentialTheory.lowerPerron_past_truncation_use_source hn p hp Θ hΘne hΘ hΘbdd gC
  have hmb : ∀ z ∈ closure Θ, m ≤ g z := by
    intro z hz
    exact hmin ⟨z,hz⟩
  have hMb : ∀ z ∈ closure Θ, g z ≤ M := by
    intro z hz
    exact hmax ⟨z,hz⟩
  have hext (v : PParabolic.Space n × ℝ → EReal) (hv : v ∈ PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p D fD)
      (hb : ∀ z ∈ D, (m : EReal) ≤ v z ∧ v z ≤ (M : EReal)) :
      PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension Θ v m ∈ PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p Θ fΘ ∧
      ∀ z ∈ D, PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension Θ v m z = v z := by
    have hsub : PParabolic.IsSubparabolic p D v := hv.1
    have hclass := (PParabolic.Perron.Internal.Comparison.constant_future_extension_source hn p hp Θ hΘ hΘbdd v m M hsub hb).2
      g hg hmb hv
    refine ⟨hclass, ?_⟩
    intro z hz
    simp [PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension, (show z.2 < 0 from hz.2)]
  refine ⟨m,M,⟨zmin.1,zmin.2,hminval,hmb⟩,⟨zmax.1,zmax.2,hmaxval,hMb⟩,?_,?_⟩
  · exact fun v hv hb => hext v hv hb
  · intro z hz
    have hPE := hPastEnv z hz
    change PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p D fD z = _ at hPE
    rw [hPE]
    apply iSup_le
    intro v
    have he := hext v.1.1 v.1.2 v.2
    calc
      v.1.1 z = PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension Θ v.1.1 m z := (he.2 z hz).symm
      _ ≤ PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p Θ fΘ z := by
        exact le_iSup (fun w : PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p Θ fΘ => w.1 z)
          ⟨PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension Θ v.1.1 m,he.1⟩


/-- The past competitors extend and yield the source envelope inequality,
for the original continuous datum on the closed domain. -/
theorem _root_.PParabolic.Perron.Internal.PotentialTheory.lower_perron_past_future_extension_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (Θ : Set (PParabolic.Space n × ℝ)) (hΘne : Θ.Nonempty) (hΘ : IsOpen Θ)
    (hΘbdd : Bornology.IsBounded Θ) (g : ContinuousMap (closure Θ) ℝ) :
    let D := PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ
    let fΘ : ContinuousMap (frontier Θ) ℝ :=
      ⟨fun ζ => g ⟨ζ.1, frontier_subset_closure ζ.property⟩,
        g.continuous.comp (Continuous.subtype_mk continuous_subtype_val
          (fun ζ => frontier_subset_closure ζ.property))⟩
    let fD : ContinuousMap (frontier D) ℝ :=
      ⟨fun ζ => g ⟨ζ.1, (closure_mono (show D ⊆ Θ from inter_subset_left))
          (frontier_subset_closure ζ.property)⟩,
        g.continuous.comp (Continuous.subtype_mk continuous_subtype_val
          (fun ζ => (closure_mono (show D ⊆ Θ from inter_subset_left))
            (frontier_subset_closure ζ.property)))⟩
    ∃ m M : ℝ,
      (∃ z : closure Θ, g z = m ∧ ∀ y : closure Θ, m ≤ g y) ∧
      (∃ z : closure Θ, g z = M ∧ ∀ y : closure Θ, g y ≤ M) ∧
      (∀ v ∈ PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p D fD,
        (∀ z ∈ D, (m : EReal) ≤ v z ∧ v z ≤ (M : EReal)) →
        PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension Θ v m ∈ PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p Θ fΘ ∧
        ∀ z ∈ D, PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension Θ v m z = v z) ∧
      ∀ z ∈ D, PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p D fD z ≤ PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p Θ fΘ z := by
  classical
  let gext : PParabolic.Space n × ℝ → ℝ := fun z =>
    if hz : z ∈ closure Θ then g ⟨z,hz⟩ else 0
  have heq (z : PParabolic.Space n × ℝ) (hz : z ∈ closure Θ) : gext z = g ⟨z,hz⟩ := by
    simp [gext,hz]
  have hcont : ContinuousOn gext (closure Θ) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hfun : (fun z : closure Θ => gext z.1) = g := by
      funext z
      exact heq z.1 z.2
    change Continuous (fun z : closure Θ => gext z.1)
    rw [hfun]
    exact g.continuous
  have h := Wiener.PotentialTheory.lower_perron_past_future_extension_ambient hn p hp Θ hΘne hΘ hΘbdd gext hcont
  dsimp only at h ⊢
  let D : Set (PParabolic.Space n × ℝ) := PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ
  let fΘ : ContinuousMap (frontier Θ) ℝ :=
    ⟨fun ζ => g ⟨ζ.1, frontier_subset_closure ζ.property⟩,
      g.continuous.comp (Continuous.subtype_mk continuous_subtype_val
        (fun ζ => frontier_subset_closure ζ.property))⟩
  let fD : ContinuousMap (frontier D) ℝ :=
    ⟨fun ζ => g ⟨ζ.1, (closure_mono (show D ⊆ Θ from inter_subset_left))
        (frontier_subset_closure ζ.property)⟩,
      g.continuous.comp (Continuous.subtype_mk continuous_subtype_val
        (fun ζ => (closure_mono (show D ⊆ Θ from inter_subset_left))
          (frontier_subset_closure ζ.property)))⟩
  let eΘ : ContinuousMap (frontier Θ) ℝ :=
    ⟨fun ζ => gext ζ.1, (hcont.mono frontier_subset_closure).domRestrict⟩
  let eD : ContinuousMap (frontier D) ℝ :=
    ⟨fun ζ => gext ζ.1, (hcont.mono (frontier_subset_closure.trans
      (closure_mono (show D ⊆ Θ from inter_subset_left)))).domRestrict⟩
  have hΘeq : eΘ = fΘ := by
    ext ζ
    exact heq ζ.1 (frontier_subset_closure ζ.property)
  have hDeq : eD = fD := by
    ext ζ
    exact heq ζ.1 ((closure_mono inter_subset_left) (frontier_subset_closure ζ.property))
  change ∃ m M, (∃ z ∈ closure Θ, gext z = m ∧ ∀ y ∈ closure Θ, m ≤ gext y) ∧
    (∃ z ∈ closure Θ, gext z = M ∧ ∀ y ∈ closure Θ, gext y ≤ M) ∧
    (∀ v ∈ PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p D eD,
      (∀ z ∈ D, (m : EReal) ≤ v z ∧ v z ≤ (M : EReal)) →
      PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension Θ v m ∈ PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p Θ eΘ ∧
      ∀ z ∈ D, PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension Θ v m z = v z) ∧
    ∀ z ∈ D, PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p D eD z ≤ PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p Θ eΘ z at h
  rw [hΘeq,hDeq] at h
  obtain ⟨m,M,⟨z,hz,hzval,hmin⟩,⟨w,hw,hwval,hmax⟩,hext,henv⟩ := h
  refine ⟨m,M,⟨⟨z,hz⟩,?_,?_⟩,⟨⟨w,hw⟩,?_,?_⟩,hext,henv⟩
  · simpa only [heq z hz] using hzval
  · intro y
    simpa only [heq y.1 y.2] using hmin y.1 y.2
  · simpa only [heq w hw] using hwval
  · intro y
    simpa only [heq y.1 y.2] using hmax y.1 y.2

end Wiener.PotentialTheory
end
