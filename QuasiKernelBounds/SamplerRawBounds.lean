import QuasiKernelBounds.SamplerRaw
import QuasiKernelBounds.SamplerCalibration

set_option autoImplicit false

namespace QuasiKernelBounds.SamplerRaw

open BorelGraphMission FiniteLaw
attribute [local instance] Classical.propDecidable

variable {n c k : ℕ} {T eta xi : ℝ}
  (H : HeavyProcess n c k) (P : SamplerParameters T eta xi H.D) (hHEps : H.eps = P.eps)
  (D : Digraph (Fin n)) (hD : IsOriented D)

private noncomputable def marginal (τ : ClassLabelTags c k) (x : Fin n) : ℝ :=
  (law H P hHEps D hD τ).prob (fun ω => x ∈ picked H P hHEps τ ω)

private theorem prob_heavy_only (τ : ClassLabelTags c k) (E : (Fin c → Option (Fin k)) → Prop) :
    (law H P hHEps D hD τ).prob (fun ω => E ω.1) = (H.law τ).prob E := by
  have heq : (fun ω : RawOutcome n c k P.bins => E ω.1) = (fun ω => E ω.1 ∧ True) :=
    funext fun _ => (and_true _).symm
  rw [heq, law, prob_tensor_and _ _ E (fun _ => True), prob_true, mul_one]

private theorem prob_light_only (τ : ClassLabelTags c k) (E : LowProcess.Outcome n c k P.bins → Prop) :
    (law H P hHEps D hD τ).prob (fun ω => E ω.2) = (low H P hHEps D hD τ).law.prob E := by
  have heq : (fun ω : RawOutcome n c k P.bins => E ω.2) = (fun ω => True ∧ E ω.2) :=
    funext fun _ => (true_and _).symm
  rw [heq, law, prob_tensor_and _ _ (fun _ => True) E, prob_true, one_mul]

private theorem marginal_high (τ : ClassLabelTags c k) {x : Fin n} (hx : H.high x) :
    marginal H P hHEps D hD τ x = (H.law τ).prob (fun ω => H.selected τ ω x) := by
  unfold marginal
  calc
    _ = (law H P hHEps D hD τ).prob (fun ω => H.selected τ ω.1 x) := by
      apply prob_congr
      intro ω _
      exact mem_picked_high H P hHEps τ ω hx
    _ = _ := prob_heavy_only H P hHEps D hD τ (fun ω => H.selected τ ω x)

private theorem marginal_low (τ : ClassLabelTags c k) {x : Fin n} (hx : ¬ H.high x) :
    marginal H P hHEps D hD τ x = (low H P hHEps D hD τ).law.prob
      (fun ω => LowProcess.picked (P := lowCandidates H P τ hHEps) ω x) := by
  unfold marginal
  calc
    _ = (law H P hHEps D hD τ).prob
        (fun ω => LowProcess.picked (P := lowCandidates H P τ hHEps) ω.2 x) := by
      apply prob_congr
      intro ω _
      exact mem_picked_low H P hHEps τ ω hx
    _ = _ := prob_light_only H P hHEps D hD τ
      (fun ω => LowProcess.picked (P := lowCandidates H P τ hHEps) ω x)

private theorem marginal_low_ge (τ : ClassLabelTags c k) {x : Fin n} (hx : ¬ H.high x)
    (ht : tagMatch H.classOf H.label H.high τ x) :
    (1 - P.beta) * ((P.K : ℝ) / H.D) * P.lambda ≤ marginal H P hHEps D hD τ x := by
  rw [marginal_low H P hHEps D hD τ hx, LowProcess.prob_picked]
  let C := lowCandidates H P τ hHEps
  have hs := C.prob_survives_ge x (show C.allowed x from ⟨hx,ht⟩)
    (lowCandidate_cap_pos H P) (H.class_bound (H.classOf x))
    (lowCandidate_markov_size H P τ hHEps)
  rw [lowCandidate_rate H P τ hHEps] at hs
  simpa only [mul_comm P.lambda] using mul_le_mul_of_nonneg_left hs P.lambda_pos.le

theorem marginal_lower (τ : ClassLabelTags c k) (x : Fin n)
    (ht : tagMatch H.classOf H.label H.high τ x) :
    4 * (T / H.D) ≤ marginal H P hHEps D hD τ x := by
  by_cases hx : H.high x
  · rw [marginal_high H P hHEps D hD τ hx, H.prob_selected, if_pos ⟨hx, ht⟩, hHEps]
    exact P.heavy_bound
  · exact P.raw_bound.trans (marginal_low_ge H P hHEps D hD τ hx ht)

private theorem high_pair (τ : ClassLabelTags c k) {x y : Fin n}
    (hx : H.high x) (hy : H.high y) (hc : H.classOf x ≠ H.classOf y) :
    (law H P hHEps D hD τ).prob (fun ω => x ∈ picked H P hHEps τ ω ∧ y ∈ picked H P hHEps τ ω) =
      marginal H P hHEps D hD τ x * marginal H P hHEps D hD τ y := by
  rw [marginal_high H P hHEps D hD τ hx, marginal_high H P hHEps D hD τ hy,
    ← H.prob_selected_pair τ hc, ← prob_heavy_only H P hHEps D hD τ]
  apply prob_congr
  intro ω _
  exact and_congr (mem_picked_high H P hHEps τ ω hx) (mem_picked_high H P hHEps τ ω hy)

private theorem mixed_pair (τ : ClassLabelTags c k) {x y : Fin n} (hx : H.high x) (hy : ¬ H.high y) :
    (law H P hHEps D hD τ).prob (fun ω => x ∈ picked H P hHEps τ ω ∧ y ∈ picked H P hHEps τ ω) =
      marginal H P hHEps D hD τ x * marginal H P hHEps D hD τ y := by
  rw [marginal_high H P hHEps D hD τ hx, marginal_low H P hHEps D hD τ hy]
  calc
    _ = (law H P hHEps D hD τ).prob (fun ω => H.selected τ ω.1 x ∧
        LowProcess.picked (P := lowCandidates H P τ hHEps) ω.2 y) := by
      apply prob_congr
      intro ω _
      exact and_congr (mem_picked_high H P hHEps τ ω hx) (mem_picked_low H P hHEps τ ω hy)
    _ = _ := prob_tensor_and (H.law τ) (low H P hHEps D hD τ).law
      (fun ω => H.selected τ ω x) (fun ω => LowProcess.picked (P := lowCandidates H P τ hHEps) ω y)

private theorem low_pair (τ : ClassLabelTags c k) {x y : Fin n}
    (hx : ¬ H.high x) (hy : ¬ H.high y) (hc : H.classOf x ≠ H.classOf y)
    (hl : H.label x ≠ H.label y) :
    (law H P hHEps D hD τ).prob (fun ω => x ∈ picked H P hHEps τ ω ∧ y ∈ picked H P hHEps τ ω) ≤
      ((P.K : ℝ) / H.D)^2 * P.lambda^2 + ((P.K : ℝ) / H.D)^2 / (P.bins : ℝ) := by
  calc
    _ = (law H P hHEps D hD τ).prob (fun ω =>
        LowProcess.picked (P := lowCandidates H P τ hHEps) ω.2 x ∧
          LowProcess.picked (P := lowCandidates H P τ hHEps) ω.2 y) := by
      apply prob_congr
      intro ω _
      exact and_congr (mem_picked_low H P hHEps τ ω hx) (mem_picked_low H P hHEps τ ω hy)
    _ = (low H P hHEps D hD τ).law.prob (fun ω =>
        LowProcess.picked (P := lowCandidates H P τ hHEps) ω x ∧
          LowProcess.picked (P := lowCandidates H P τ hHEps) ω y) :=
      prob_light_only H P hHEps D hD τ (fun ω =>
        LowProcess.picked (P := lowCandidates H P τ hHEps) ω x ∧
          LowProcess.picked (P := lowCandidates H P τ hHEps) ω y)
    _ ≤ _ := by
      simpa only [lowCandidate_rate H P τ hHEps] using
        (low H P hHEps D hD τ).prob_picked_pair x y hc hl

private theorem factor_low_pair (r lambda beta b : ℝ) (hb : b ≠ 0) (hl : lambda ≠ 0)
    (hβ : 1 - beta ≠ 0) :
    r^2 * lambda^2 + r^2 / b =
      ((1 + 1 / (b * lambda^2)) / (1 - beta)^2) * (((1 - beta) * r * lambda)^2) := by
  field_simp [hb,hl,hβ]

private theorem factor_low_same_pair (r lambda beta b : ℝ) (hb : b ≠ 0) (hl : lambda ≠ 0)
    (hβ : 1 - beta ≠ 0) :
    r^2 / b = (1 / (b * lambda^2 * (1 - beta)^2)) * (((1 - beta) * r * lambda)^2) := by
  field_simp [hb,hl,hβ]

private theorem raw_floor_square_le (τ : ClassLabelTags c k) {x y : Fin n}
    (hx : ¬ H.high x) (hy : ¬ H.high y)
    (htx : tagMatch H.classOf H.label H.high τ x)
    (hty : tagMatch H.classOf H.label H.high τ y) :
    ((1 - P.beta) * ((P.K : ℝ) / H.D) * P.lambda)^2 ≤
      marginal H P hHEps D hD τ x * marginal H P hHEps D hD τ y := by
  have hβ : 0 ≤ 1 - P.beta := by linarith [P.beta_le]
  have hq : 0 ≤ (1 - P.beta) * ((P.K : ℝ) / H.D) * P.lambda :=
    mul_nonneg (mul_nonneg hβ (by positivity)) P.lambda_pos.le
  rw [pow_two]
  exact mul_le_mul (marginal_low_ge H P hHEps D hD τ hx htx)
    (marginal_low_ge H P hHEps D hD τ hy hty) hq (prob_nonneg _ _)

private theorem prob_of_bad_tag_left (τ : ClassLabelTags c k) {x : Fin n}
    (hx : ¬ tagMatch H.classOf H.label H.high τ x) (event : RawOutcome n c k P.bins → Prop) :
    (law H P hHEps D hD τ).prob (fun ω => x ∈ picked H P hHEps τ ω ∧ event ω) = 0 := by
  rw [← prob_false (law H P hHEps D hD τ)]
  apply prob_congr
  intro ω hw
  exact ⟨fun h => hx (support H P hHEps D hD τ ω hw h.1), False.elim⟩

theorem pair_relative (heta : 0 ≤ eta) (τ : ClassLabelTags c k) {x y : Fin n}
    (hc : H.classOf x ≠ H.classOf y) (hl : H.label x ≠ H.label y) :
    (law H P hHEps D hD τ).prob (fun ω => x ∈ picked H P hHEps τ ω ∧ y ∈ picked H P hHEps τ ω) ≤
      (1 + eta) * marginal H P hHEps D hD τ x * marginal H P hHEps D hD τ y := by
  have hη : 0 ≤ 1 + eta := by positivity
  have hp₁ : 0 ≤ marginal H P hHEps D hD τ x := prob_nonneg _ _
  have hp₂ : 0 ≤ marginal H P hHEps D hD τ y := prob_nonneg _ _
  have hr : marginal H P hHEps D hD τ x * marginal H P hHEps D hD τ y ≤
      (1 + eta) * marginal H P hHEps D hD τ x * marginal H P hHEps D hD τ y := by
    rw [mul_assoc]
    exact le_mul_of_one_le_left (mul_nonneg hp₁ hp₂) (by linarith)
  by_cases h₁ : H.high x <;> by_cases h₂ : H.high y
  · exact (high_pair H P hHEps D hD τ h₁ h₂ hc).le.trans hr
  · exact (mixed_pair H P hHEps D hD τ h₁ h₂).le.trans hr
  · rw [show (fun ω : RawOutcome n c k P.bins =>
        x ∈ picked H P hHEps τ ω ∧ y ∈ picked H P hHEps τ ω) =
      (fun ω => y ∈ picked H P hHEps τ ω ∧ x ∈ picked H P hHEps τ ω)
      from funext fun _ => propext and_comm, mixed_pair H P hHEps D hD τ h₂ h₁, mul_comm]
    exact hr
  · by_cases htx : tagMatch H.classOf H.label H.high τ x
    · by_cases hty : tagMatch H.classOf H.label H.high τ y
      · refine (low_pair H P hHEps D hD τ h₁ h₂ hc hl).trans ?_
        have hb : (P.bins : ℝ) ≠ 0 := by exact_mod_cast P.bins_pos.ne'
        have hβ : 1 - P.beta ≠ 0 := by linarith [P.beta_le]
        rw [factor_low_pair _ _ _ _ hb P.lambda_pos.ne' hβ]
        simpa only [← mul_assoc] using
          mul_le_mul P.pair_bound (raw_floor_square_le H P hHEps D hD τ h₁ h₂ htx hty)
          (sq_nonneg _) hη
      · rw [show (fun ω : RawOutcome n c k P.bins =>
          x ∈ picked H P hHEps τ ω ∧ y ∈ picked H P hHEps τ ω) =
          (fun ω => y ∈ picked H P hHEps τ ω ∧ x ∈ picked H P hHEps τ ω)
          from funext fun _ => propext and_comm, prob_of_bad_tag_left H P hHEps D hD τ hty]
        positivity
    · rw [prob_of_bad_tag_left H P hHEps D hD τ htx]
      positivity

private def sameBlock {n c k : ℕ} {T eta xi : ℝ} (H : HeavyProcess n c k)
    (P : SamplerParameters T eta xi H.D) (τ : ClassLabelTags c k)
    (ω : RawOutcome n c k P.bins) (x y : Fin n) : Prop :=
  SamplerUniform.compress (blockId H P τ ω) (H.label x) =
    SamplerUniform.compress (blockId H P τ ω) (H.label y)

private theorem raw_block_id (τ : ClassLabelTags c k) (ω : RawOutcome n c k P.bins)
    (hω : 0 < (law H P hHEps D hD τ).mass ω) {x : Fin n} (hx : x ∈ picked H P hHEps τ ω) :
    blockId H P τ ω (H.label x) =
      if H.high x then Sum.inl (H.label x) else Sum.inr (ω.2.1.1.1 (H.classOf x)) := by
  have ht := support H P hHEps D hD τ ω hω hx
  by_cases hh : H.high x
  · simpa only [hh, if_true] using blockId_high H P τ ω hh ht
  · have hcan := ((low H P hHEps D hD τ).picked_support ω.2
      (low_pos H P hHEps D hD hω) ((mem_picked_low H P hHEps τ ω hh).1 hx)).1
    simpa only [hh, if_false] using blockId_low H P hHEps τ ω hh ht hcan

private theorem low_same_pair (τ : ClassLabelTags c k) {x y : Fin n}
    (hx : ¬ H.high x) (hy : ¬ H.high y) (hc : H.classOf x ≠ H.classOf y)
    (hl : H.label x ≠ H.label y) :
    (law H P hHEps D hD τ).prob (fun ω => x ∈ picked H P hHEps τ ω ∧
      y ∈ picked H P hHEps τ ω ∧ sameBlock H P τ ω x y) ≤
        ((P.K : ℝ) / H.D)^2 / (P.bins : ℝ) := by
  calc
    _ = (law H P hHEps D hD τ).prob (fun ω =>
        ω.2.1.1.1 (H.classOf x) = ω.2.1.1.1 (H.classOf y) ∧
          LowProcess.picked (P := lowCandidates H P τ hHEps) ω.2 x ∧
          LowProcess.picked (P := lowCandidates H P τ hHEps) ω.2 y) := by
      apply prob_congr
      intro ω hω
      constructor
      · rintro ⟨h₁,h₂,hb⟩
        refine ⟨?_, (mem_picked_low H P hHEps τ ω hx).1 h₁,
          (mem_picked_low H P hHEps τ ω hy).1 h₂⟩
        have hid := (SamplerUniform.compress_eq_iff (blockId H P τ ω) _ _).1 hb
        rw [raw_block_id H P hHEps D hD τ ω hω h₁, raw_block_id H P hHEps D hD τ ω hω h₂,
          if_neg hx, if_neg hy] at hid
        exact Sum.inr.inj hid
      · rintro ⟨hb,h₁,h₂⟩
        have hx₀ := (mem_picked_low H P hHEps τ ω hx).2 h₁
        have hy₀ := (mem_picked_low H P hHEps τ ω hy).2 h₂
        refine ⟨hx₀, hy₀, (SamplerUniform.compress_eq_iff (blockId H P τ ω) _ _).2 ?_⟩
        rw [raw_block_id H P hHEps D hD τ ω hω hx₀, raw_block_id H P hHEps D hD τ ω hω hy₀,
          if_neg hx, if_neg hy, hb]
    _ = (low H P hHEps D hD τ).law.prob (fun ω =>
        ω.1.1.1 (H.classOf x) = ω.1.1.1 (H.classOf y) ∧
          LowProcess.picked (P := lowCandidates H P τ hHEps) ω x ∧
          LowProcess.picked (P := lowCandidates H P τ hHEps) ω y) :=
      prob_light_only H P hHEps D hD τ (fun ω =>
        ω.1.1.1 (H.classOf x) = ω.1.1.1 (H.classOf y) ∧
          LowProcess.picked (P := lowCandidates H P τ hHEps) ω x ∧
          LowProcess.picked (P := lowCandidates H P τ hHEps) ω y)
    _ ≤ _ := by
      simpa only [lowCandidate_rate H P τ hHEps] using
        (low H P hHEps D hD τ).prob_picked_pair_same_bin x y hc hl

private theorem same_prob_zero (τ : ClassLabelTags c k) {x y : Fin n}
    (h : ∀ ω, 0 < (law H P hHEps D hD τ).mass ω → x ∈ picked H P hHEps τ ω →
      y ∈ picked H P hHEps τ ω → ¬ sameBlock H P τ ω x y) :
    (law H P hHEps D hD τ).prob (fun ω => x ∈ picked H P hHEps τ ω ∧
      y ∈ picked H P hHEps τ ω ∧ sameBlock H P τ ω x y) = 0 := by
  rw [← prob_false (law H P hHEps D hD τ)]
  apply prob_congr
  intro ω hω
  exact ⟨fun hx => h ω hω hx.1 hx.2.1 hx.2.2, False.elim⟩

theorem pair_same_relative (hxi : 0 ≤ xi) (τ : ClassLabelTags c k) {x y : Fin n}
    (hc : H.classOf x ≠ H.classOf y) (hl : H.label x ≠ H.label y) :
    (law H P hHEps D hD τ).prob (fun ω => x ∈ picked H P hHEps τ ω ∧
      y ∈ picked H P hHEps τ ω ∧ sameBlock H P τ ω x y) ≤
        xi * marginal H P hHEps D hD τ x * marginal H P hHEps D hD τ y := by
  have hp₁ : 0 ≤ marginal H P hHEps D hD τ x := prob_nonneg _ _
  have hp₂ : 0 ≤ marginal H P hHEps D hD τ y := prob_nonneg _ _
  have hz (h : ∀ ω, 0 < (law H P hHEps D hD τ).mass ω → x ∈ picked H P hHEps τ ω →
      y ∈ picked H P hHEps τ ω → ¬ sameBlock H P τ ω x y) :
      (law H P hHEps D hD τ).prob (fun ω => x ∈ picked H P hHEps τ ω ∧
        y ∈ picked H P hHEps τ ω ∧ sameBlock H P τ ω x y) ≤
          xi * marginal H P hHEps D hD τ x * marginal H P hHEps D hD τ y :=
    (same_prob_zero H P hHEps D hD τ h).le.trans (by positivity)
  by_cases hh : H.high x ∨ H.high y
  · apply hz
    intro ω hω hx hy hb
    have hid := (SamplerUniform.compress_eq_iff (blockId H P τ ω) _ _).1 hb
    rw [raw_block_id H P hHEps D hD τ ω hω hx, raw_block_id H P hHEps D hD τ ω hω hy] at hid
    by_cases hx₁ : H.high x <;> by_cases hy₁ : H.high y <;>
      simp [hx₁, hy₁, hl] at hid hh
  · push Not at hh
    by_cases htx : tagMatch H.classOf H.label H.high τ x
    · by_cases hty : tagMatch H.classOf H.label H.high τ y
      · refine (low_same_pair H P hHEps D hD τ hh.1 hh.2 hc hl).trans ?_
        have hb : (P.bins : ℝ) ≠ 0 := by exact_mod_cast P.bins_pos.ne'
        have hβ : 1 - P.beta ≠ 0 := by linarith [P.beta_le]
        rw [factor_low_same_pair _ _ _ _ hb P.lambda_pos.ne' hβ]
        simpa only [← mul_assoc] using
          mul_le_mul P.same_bound (raw_floor_square_le H P hHEps D hD τ hh.1 hh.2 htx hty)
          (sq_nonneg _) hxi
      · exact hz (fun ω hω _ hy _ => hty (support H P hHEps D hD τ ω hω hy))
    · exact hz (fun ω hω hx _ _ => htx (support H P hHEps D hD τ ω hω hx))

/-- The tagged heavy and light samplers with all the raw moment bounds used
by the independent marginal calibration. -/
noncomputable def rawSample (hT : 0 ≤ T) (heta : 0 ≤ eta) (hxi : 0 ≤ xi) :
    TagRawSample H.classOf H.label H.high (T / H.D) eta xi where
  Outcome := RawOutcome n c k P.bins
  finiteOutcome := inferInstance
  law := law H P hHEps D hD
  picked := picked H P hHEps
  block τ ω := SamplerUniform.compress (blockId H P τ ω)
  q_nonneg := div_nonneg hT (by positivity)
  support τ ω _ hω h := support H P hHEps D hD τ ω hω h
  marginal_lower τ x h := marginal_lower H P hHEps D hD τ x h
  pair_relative τ _ _ hc hl := pair_relative H P hHEps D hD heta τ hc hl
  pair_same_relative τ _ _ hc hl := pair_same_relative H P hHEps D hD hxi τ hc hl

end QuasiKernelBounds.SamplerRaw
