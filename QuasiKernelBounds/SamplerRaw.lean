import QuasiKernelBounds.SamplerLow
import QuasiKernelBounds.SamplerSetup
import QuasiKernelBounds.SamplerUniform

set_option autoImplicit false

namespace QuasiKernelBounds.SamplerRaw

open BorelGraphMission FiniteLaw
attribute [local instance] Classical.propDecidable

variable {n c k : ℕ} {T eta xi : ℝ}
  (H : HeavyProcess n c k) (P : SamplerParameters T eta xi H.D) (hHEps : H.eps = P.eps)
  (D : Digraph (Fin n)) (hD : IsOriented D)

abbrev RawOutcome (n c k t : ℕ) := (Fin c → Option (Fin k)) × LowProcess.Outcome n c k t

noncomputable def low (τ : ClassLabelTags c k) :
    LowProcess (lowCandidates H P τ hHEps) D P.cap P.lambda :=
  LowProcess.ofBounds (lowCandidates H P τ hHEps) D hD P.cap P.lambda P.lambda_pos.le P.lambda_upper

noncomputable def law (τ : ClassLabelTags c k) : FiniteLaw (RawOutcome n c k P.bins) :=
  (H.law τ).tensor (low H P hHEps D hD τ).law

def blockId (τ : ClassLabelTags c k) (ω : RawOutcome n c k P.bins) :
    Fin k → SamplerUniform.Block k P.bins :=
  SamplerUniform.blockId τ.2 ω.2.1.1.2

noncomputable def picked (τ : ClassLabelTags c k) (ω : RawOutcome n c k P.bins) : Finset (Fin n) :=
  Finset.univ.filter (fun x =>
    if H.high x then H.selected τ ω.1 x else LowProcess.picked (P := lowCandidates H P τ hHEps) ω.2 x)

theorem mem_picked_high (τ : ClassLabelTags c k) (ω : RawOutcome n c k P.bins) {x : Fin n}
    (hx : H.high x) : x ∈ picked H P hHEps τ ω ↔ H.selected τ ω.1 x := by
  simp [picked, hx]

theorem mem_picked_low (τ : ClassLabelTags c k) (ω : RawOutcome n c k P.bins) {x : Fin n}
    (hx : ¬ H.high x) : x ∈ picked H P hHEps τ ω ↔ LowProcess.picked (P := lowCandidates H P τ hHEps) ω.2 x := by
  simp [picked, hx]

theorem low_pos {τ : ClassLabelTags c k} {ω : RawOutcome n c k P.bins}
    (hω : 0 < (law H P hHEps D hD τ).mass ω) : 0 < (low H P hHEps D hD τ).law.mass ω.2 :=
  pos_of_mul_pos_right hω ((H.law τ).nonneg _)

theorem support (τ : ClassLabelTags c k) (ω : RawOutcome n c k P.bins)
    (hω : 0 < (law H P hHEps D hD τ).mass ω) {x : Fin n} (hx : x ∈ picked H P hHEps τ ω) :
    tagMatch H.classOf H.label H.high τ x := by
  by_cases hh : H.high x
  · exact H.selected_tagMatch ((mem_picked_high H P hHEps τ ω hh).1 hx)
  · exact ((low H P hHEps D hD τ).picked_support ω.2 (low_pos H P hHEps D hD hω)
      ((mem_picked_low H P hHEps τ ω hh).1 hx)).2.2

theorem tag_high {τ : ClassLabelTags c k} {x : Fin n}
    (hx : H.high x) (hτ : tagMatch H.classOf H.label H.high τ x) :
    τ.1 (H.classOf x) = true ∧ τ.2 (H.label x) = true := by
  simpa [tagMatch, hx] using hτ

theorem tag_low {τ : ClassLabelTags c k} {x : Fin n}
    (hx : ¬ H.high x) (hτ : tagMatch H.classOf H.label H.high τ x) :
    τ.1 (H.classOf x) = false ∧ τ.2 (H.label x) = false := by
  simpa [tagMatch, hx] using hτ

theorem blockId_high (τ : ClassLabelTags c k) (ω : RawOutcome n c k P.bins)
    {x : Fin n} (hx : H.high x) (hτ : tagMatch H.classOf H.label H.high τ x) :
    blockId H P τ ω (H.label x) = Sum.inl (H.label x) := by
  simp [blockId, SamplerUniform.blockId, (tag_high H hx hτ).2]

theorem blockId_low (τ : ClassLabelTags c k) (ω : RawOutcome n c k P.bins)
    {x : Fin n} (hx : ¬ H.high x) (hτ : tagMatch H.classOf H.label H.high τ x)
    (hc : (lowCandidates H P τ hHEps).candidate ω.2.1 x) :
    blockId H P τ ω (H.label x) = Sum.inr (ω.2.1.1.1 (H.classOf x)) := by
  have heq : ω.2.1.1.1 (H.classOf x) = ω.2.1.1.2 (H.label x) := hc.1
  simp [blockId, SamplerUniform.blockId, (tag_low H hx hτ).2, heq]

theorem rawWithin (hproper : ∀ x y, H.classOf x = H.classOf y → D.Arc x y → H.label x ≠ H.label y)
    (τ : ClassLabelTags c k) (ω : RawOutcome n c k P.bins) (hω : 0 < (law H P hHEps D hD τ).mass ω)
    {x y : Fin n} (hx : x ∈ picked H P hHEps τ ω) (hy : y ∈ picked H P hHEps τ ω)
    (hc : H.classOf x = H.classOf y) (hxy : D.Arc x y) :
    SamplerUniform.compress (blockId H P τ ω) (H.label x) =
        SamplerUniform.compress (blockId H P τ ω) (H.label y) ∧
      SamplerUniform.fineOrder (blockId H P τ ω) ω.2.2.1 (H.label x) <
        SamplerUniform.fineOrder (blockId H P τ ω) ω.2.2.1 (H.label y) := by
  have ht₁ := support H P hHEps D hD τ ω hω hx
  have ht₂ := support H P hHEps D hD τ ω hω hy
  by_cases h₁ : H.high x <;> by_cases h₂ : H.high y
  · exact (hproper x y hc hxy (H.selected_same_label ((mem_picked_high H P hHEps τ ω h₁).1 hx)
      ((mem_picked_high H P hHEps τ ω h₂).1 hy) hc)).elim
  · have hl := (tag_high H h₁ ht₁).1
    rw [hc, (tag_low H h₂ ht₂).1] at hl
    exact Bool.noConfusion hl
  · have hl := (tag_low H h₁ ht₁).1
    rw [hc, (tag_high H h₂ ht₂).1] at hl
    exact Bool.noConfusion hl
  · let L := low H P hHEps D hD τ
    have hL := low_pos H P hHEps D hD hω
    have hpx := (mem_picked_low H P hHEps τ ω h₁).1 hx
    have hpy := (mem_picked_low H P hHEps τ ω h₂).1 hy
    have hb₁ := blockId_low H P hHEps τ ω h₁ ht₁ (L.picked_support ω.2 hL hpx).1
    have hb₂ := blockId_low H P hHEps τ ω h₂ ht₂ (L.picked_support ω.2 hL hpy).1
    have hb : blockId H P τ ω (H.label x) = blockId H P τ ω (H.label y) := by rw [hb₁, hb₂, hc]
    have hl := (L.local_support ω.2.1 ω.2.2.1 ω.2.2.2 (L.law_positive ω.2 hL).2 (H.classOf x)).2
    have hmem₁ : x ∈ ω.2.2.2 (H.classOf x) := hpx
    have hmem₂ : y ∈ ω.2.2.2 (H.classOf x) := by
      rw [hc]
      exact hpy
    refine ⟨(SamplerUniform.compress_eq_iff _ _ _).2 hb, (SamplerUniform.fineOrder_lt_iff _ _ hb).2 ?_⟩
    unfold SamplerUniform.finePos
    rw [hb₁, hb₂, ← hc]
    exact hl hmem₁ hmem₂ hxy

theorem mean_law_order (τ : ClassLabelTags c k)
    (f : (Fin k → Fin P.bins) → LowProcess.FineDraw k P.bins → ℝ) :
    (law H P hHEps D hD τ).mean (fun ω => f ω.2.1.1.2 ω.2.2.1) =
      (classLabelBinLaw c k P.bins P.bins_pos).mean
        (fun bin => (LowProcess.fineLaw k P.bins).mean (fun fine => f bin.2 fine)) := by
  classical
  simp only [law, LowProcess.law, LowProcess.condLaw, mean_tensor,
    mean_join, mean_const, CandidateProcess.law, classLabelBinLaw]

end QuasiKernelBounds.SamplerRaw



