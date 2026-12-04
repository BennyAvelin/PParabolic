/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.Cubes
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
namespace Wiener.Resolutivity.Dirichlet
open Set MeasureTheory Filter Wiener
open scoped ENNReal Topology


private theorem dr9_exists_strictMono_tendsto_of_ae
    {a b : ℝ} (hab : a < b) {P : ℝ → Prop}
    (hP : ∀ᵐ t ∂volume.restrict (Ioo a b), P t) :
    ∃ s : ℕ → ℝ, StrictMono s ∧ Tendsto s atTop (𝓝 b) ∧
      ∀ j, s j ∈ Ioo a b ∧ P (s j) := by
  let S : Set ℝ := {t | t ∈ Ioo a b ∧ P t}
  have hcofinal : ∀ c : ℝ, c < b → ∃ t ∈ S, c < t := by
    intro c hcb
    let J : Set ℝ := Ioo (max a c) b
    have hleft : max a c < b := max_lt hab hcb
    have hJ : J ⊆ Ioo a b := by
      intro t ht
      exact ⟨lt_of_le_of_lt (le_max_left a c) ht.1, ht.2⟩
    have hPj : ∀ᵐ t ∂volume.restrict J, P t :=
      hP.filter_mono (ae_mono (Measure.restrict_mono hJ le_rfl))
    obtain ⟨t, htJ, hPt⟩ :=
      Measure.exists_mem_of_measure_ne_zero_of_ae
        (μ := volume) (s := J)
        (ne_of_gt ((Measure.measure_Ioo_pos volume).2 hleft)) hPj
    refine ⟨t, ?_, ?_⟩
    · exact ⟨hJ htJ, hPt⟩
    · exact lt_of_le_of_lt (le_max_right a c) htJ.1
  have hSupper : b ∈ upperBounds S := by
    intro t htS
    exact htS.1.2.le
  have hSnonempty : S.Nonempty := by
    obtain ⟨t, htS, _⟩ := hcofinal a hab
    exact ⟨t, htS⟩
  have hSleast : b ∈ lowerBounds (upperBounds S) := by
    intro y hy
    by_contra hnot
    have hyb : y < b := lt_of_not_ge hnot
    obtain ⟨t, htS, hyt⟩ := hcofinal y hyb
    exact (not_lt_of_ge (hy htS)) hyt
  have hLUB : IsLUB S b := ⟨hSupper, hSleast⟩
  have hbnot : b ∉ S := by
    rintro ⟨ht, _⟩
    exact (lt_irrefl b ht.2)
  obtain ⟨s, hsStrict, hslt, hsTendsto, hsMem⟩ :=
    hLUB.exists_seq_strictMono_tendsto_of_notMem hbnot hSnonempty
  refine ⟨s, hsStrict, hsTendsto, ?_⟩
  intro j
  exact hsMem j


theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_select_good_times {a b T : ℝ} (hT : 0 < T) (hba : a = b-T) (P : ℝ → Prop)
    (hP : ∀ᵐ s ∂(volume : Measure ℝ).restrict (Ioo a b), P s) :
    ∃ s : ℕ → ℝ, StrictMono s ∧ Tendsto s atTop (𝓝 b) ∧
      ∀ m, a < s m ∧ s m < b ∧ P (s m) := by
  have hab : a < b := by linarith
  obtain ⟨s,hs,ht,hmem⟩ := Wiener.Resolutivity.Dirichlet.dr9_exists_strictMono_tendsto_of_ae hab hP
  exact ⟨s,hs,ht,fun m => ⟨(hmem m).1.1,(hmem m).1.2,(hmem m).2⟩⟩

theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_good_times_cover_receiver {s : ℕ → ℝ} {t₀ T lambda : ℝ}
    (hbelow : ∀ m, s m < t₀-T) (hlim : Tendsto s atTop (𝓝 (t₀-T))) :
    Ioo (t₀-(1-lambda)*T) t₀ ⊆ ⋃ m, Ioo (s m+lambda*T) (s m+T) := by
  intro t ht
  have hlt : t-T < t₀-T := by linarith [ht.2]
  obtain ⟨m,hm⟩ := (hlim.eventually (Ioi_mem_nhds hlt)).exists
  refine mem_iUnion.mpr ⟨m, ?_, ?_⟩ <;> nlinarith [hbelow m, ht.1]

theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_ae_receiver_union {n : ℕ} {K : Set (PParabolic.Space n)}
    {a b : ℝ} (hK : MeasurableSet K) (P : PParabolic.Space n × ℝ → Prop)
    (I : ℕ → Set ℝ) (hI : ∀ m, MeasurableSet (I m))
    (hcover : Ioo a b ⊆ ⋃ m, I m)
    (hgood : ∀ m, ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict (K ×ˢ I m), P z) :
    ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict (K ×ˢ Ioo a b), P z := by
  have hall : ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)), ∀ m, z ∈ K ×ˢ I m → P z := by
    apply ae_all_iff.mpr
    intro m
    exact (ae_restrict_iff' (hK.prod (hI m))).mp (hgood m)
  apply (ae_restrict_iff' (hK.prod measurableSet_Ioo)).2
  filter_upwards [hall] with z hz hzmem
  obtain ⟨m,hm⟩ := mem_iUnion.mp (hcover hzmem.2)
  exact hz m ⟨hzmem.1,hm⟩
end Wiener.Resolutivity.Dirichlet
