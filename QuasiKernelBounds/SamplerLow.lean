import QuasiKernelBounds.SamplerLabelOrder

set_option autoImplicit false

namespace QuasiKernelBounds

open BorelGraphMission FiniteLaw
attribute [local instance] Classical.propDecidable

/-- The local forward sampler after proposing and capping candidates. -/
structure LowProcess {n c k t : ℕ} (P : CandidateProcess n c k t) (D : Digraph (Fin n))
    (cap : ℕ) (rate : ℝ) where
  samples : ∀ ω i, LabelOrderedSample D P.label (P.survivors cap ω i) rate

namespace LowProcess

variable {n c k t : ℕ} {P : CandidateProcess n c k t} {D : Digraph (Fin n)}
  {cap : ℕ} {rate : ℝ} (L : LowProcess P D cap rate)

abbrev FineDraw (k t : ℕ) := (Fin k ⊕ Fin t) → Equiv.Perm (Fin k)
abbrev ClassDraw (n c : ℕ) := Fin c → Finset (Fin n)

abbrev Outcome (n c k t : ℕ) :=
  Σ _ : CandidateProcess.Outcome n c k t, Σ _ : FineDraw k t, ClassDraw n c

noncomputable def fineLaw (k t : ℕ) : FiniteLaw (FineDraw k t) :=
  product fun _ : Fin k ⊕ Fin t => uniform

noncomputable def classDrawLaw (ω : CandidateProcess.Outcome n c k t)
    (fine : FineDraw k t) : FiniteLaw (ClassDraw n c) :=
  product fun i => (L.samples ω i).law (fine (Sum.inr (ω.1.1 i)))

noncomputable def condLaw (ω : CandidateProcess.Outcome n c k t) :
    FiniteLaw (Σ _ : FineDraw k t, ClassDraw n c) :=
  (fineLaw k t).join (L.classDrawLaw ω)

noncomputable def law : FiniteLaw (Outcome n c k t) :=
  P.law.join L.condLaw

omit L in
def picked (ω : Outcome n c k t) (x : Fin n) : Prop := x ∈ ω.2.2 (P.classOf x)

theorem local_support (ω : CandidateProcess.Outcome n c k t) (fine : FineDraw k t)
    (A : ClassDraw n c) (hmass : 0 < (L.classDrawLaw ω fine).mass A) (i : Fin c) :
    A i ⊆ P.survivors cap ω i ∧
      IsForward D P.label (fine (Sum.inr (ω.1.1 i))) (A i) := by
  have hpos : 0 < ((L.samples ω i).law (fine (Sum.inr (ω.1.1 i)))).mass (A i) := by
    apply hmass.trans_le
    calc
      _ ≤ (L.classDrawLaw ω fine).prob (fun B => B i = A i) :=
        mass_le_prob_of_mem _ _ A rfl
      _ = _ := by
        unfold classDrawLaw
        rw [prob_product_one _ i (fun B => B = A i), prob_eq_mass]
  exact (L.samples ω i).supported _ _ hpos

theorem law_positive (ω : Outcome n c k t) (hω : 0 < L.law.mass ω) :
    0 < P.law.mass ω.1 ∧ 0 < (L.classDrawLaw ω.1 ω.2.1).mass ω.2.2 := by
  change 0 < P.law.mass ω.1 *
    ((fineLaw k t).mass ω.2.1 * (L.classDrawLaw ω.1 ω.2.1).mass ω.2.2) at hω
  exact ⟨pos_of_mul_pos_left hω ((L.condLaw ω.1).nonneg _),
    pos_of_mul_pos_right (pos_of_mul_pos_right hω (P.law.nonneg _)) ((fineLaw k t).nonneg _)⟩

theorem candidate_allowed (ω : CandidateProcess.Outcome n c k t) (x : Fin n)
    (hω : 0 < P.law.mass ω) (hx : P.candidate ω x) : P.allowed x := by
  have h := hω.trans_le (P.law.mass_le_prob_of_mem (fun ω => P.candidate ω x) ω hx)
  rw [P.prob_candidate] at h
  split_ifs at h with ha
  · exact ha
  · exact (lt_irrefl 0 h).elim

theorem picked_support (ω : Outcome n c k t) (hω : 0 < L.law.mass ω)
    {x : Fin n} (hx : picked (P := P) ω x) :
    P.candidate ω.1 x ∧ P.allowed x := by
  have hpos := L.law_positive ω hω
  have hs := (L.local_support ω.1 ω.2.1 ω.2.2 hpos.2 (P.classOf x)).1 hx
  have hcan := ((P.mem_survivors cap ω.1 _ x).1 hs).2.2
  exact ⟨hcan, candidate_allowed _ _ hpos.1 hcan⟩

theorem cond_prob_picked (ω : CandidateProcess.Outcome n c k t) (x : Fin n) :
    (L.condLaw ω).prob (fun a => picked (P := P) ⟨ω,a⟩ x) =
      if x ∈ P.survivors cap ω (P.classOf x) then rate else 0 := by
  unfold condLaw
  rw [prob_join]
  change (fineLaw k t).mean (fun fine => (L.classDrawLaw ω fine).prob
    (fun A => x ∈ A (P.classOf x))) = _
  simp only [classDrawLaw]
  rw [show (fun fine : FineDraw k t => (product fun i =>
          (L.samples ω i).law (fine (Sum.inr (ω.1.1 i)))).prob (fun A => x ∈ A (P.classOf x))) =
      (fun fine => ((L.samples ω (P.classOf x)).law
        (fine (Sum.inr (ω.1.1 (P.classOf x))))).prob (fun S => x ∈ S)) from
    funext fun fine => prob_product_one _ _ (fun S => x ∈ S)]
  unfold fineLaw
  rw [mean_product_one (fun _ : Fin k ⊕ Fin t => (uniform : FiniteLaw (Equiv.Perm (Fin k))))
    (Sum.inr (ω.1.1 (P.classOf x)))
    (fun π => ((L.samples ω (P.classOf x)).law π).prob (fun S => x ∈ S))]
  exact (L.samples ω (P.classOf x)).marginal x

theorem prob_picked (x : Fin n) :
    L.law.prob (fun ω => picked (P := P) ω x) =
      rate * P.law.prob (fun ω => x ∈ P.survivors cap ω (P.classOf x)) := by
  rw [law, prob_join]
  conv => rhs; rw [prob, ← mean_mul_left]
  apply mean_congr
  intro ω _
  rw [L.cond_prob_picked]
  split_ifs <;> simp [*]

theorem cond_prob_pair_diff_bin (ω : CandidateProcess.Outcome n c k t) (x y : Fin n)
    (hb : ω.1.1 (P.classOf x) ≠ ω.1.1 (P.classOf y)) :
    (L.condLaw ω).prob (fun a => picked (P := P) ⟨ω,a⟩ x ∧ picked (P := P) ⟨ω,a⟩ y) =
      (if x ∈ P.survivors cap ω (P.classOf x) then rate else 0) *
        (if y ∈ P.survivors cap ω (P.classOf y) then rate else 0) := by
  have hc : P.classOf x ≠ P.classOf y := fun h => hb (congrArg ω.1.1 h)
  have ht : (Sum.inr (ω.1.1 (P.classOf x)) : Fin k ⊕ Fin t) ≠
      Sum.inr (ω.1.1 (P.classOf y)) := fun h => hb (Sum.inr.inj h)
  unfold condLaw
  rw [prob_join]
  change (fineLaw k t).mean (fun fine => (L.classDrawLaw ω fine).prob
    (fun A => x ∈ A (P.classOf x) ∧ y ∈ A (P.classOf y))) = _
  let fx (π : Equiv.Perm (Fin k)) := ((L.samples ω (P.classOf x)).law π).prob (fun S => x ∈ S)
  let fy (π : Equiv.Perm (Fin k)) := ((L.samples ω (P.classOf y)).law π).prob (fun S => y ∈ S)
  calc
    _ = (fineLaw k t).mean (fun fine =>
        fx (fine (Sum.inr (ω.1.1 (P.classOf x)))) * fy (fine (Sum.inr (ω.1.1 (P.classOf y))))) := by
      apply mean_congr
      intro fine _
      unfold classDrawLaw
      exact prob_product_two _ hc (fun S => x ∈ S) (fun S => y ∈ S)
    _ = _ := by
      rw [fineLaw, mean_product_two _ ht fx fy]
      exact congrArg₂ (· * ·) ((L.samples ω (P.classOf x)).marginal x)
        ((L.samples ω (P.classOf y)).marginal y)

/-- Conditional pairs in the same bin need only the candidate-pair bound. -/
theorem cond_prob_pair_le (ω : CandidateProcess.Outcome n c k t) (x y : Fin n) :
    (L.condLaw ω).prob (fun a => picked (P := P) ⟨ω,a⟩ x ∧ picked (P := P) ⟨ω,a⟩ y) ≤
      if P.candidate ω x ∧ P.candidate ω y then 1 else 0 := by
  split_ifs with hc
  · exact prob_le_one _ _
  · apply le_of_eq
    rw [← prob_false (L.condLaw ω)]
    apply prob_congr
    intro a ha
    have hp : 0 < (L.classDrawLaw ω a.1).mass a.2 :=
      pos_of_mul_pos_right ha ((fineLaw k t).nonneg _)
    have h₁ := (L.local_support ω a.1 a.2 hp (P.classOf x)).1
    have h₂ := (L.local_support ω a.1 a.2 hp (P.classOf y)).1
    exact ⟨fun h => hc ⟨((P.mem_survivors cap ω _ x).1 (h₁ h.1)).2.2,
      ((P.mem_survivors cap ω _ y).1 (h₂ h.2)).2.2⟩, False.elim⟩

theorem prob_picked_pair_same_bin (x y : Fin n) (hc : P.classOf x ≠ P.classOf y)
    (hl : P.label x ≠ P.label y) :
    L.law.prob (fun ω => ω.1.1.1 (P.classOf x) = ω.1.1.1 (P.classOf y) ∧
      picked (P := P) ω x ∧ picked (P := P) ω y) ≤ P.rate ^ 2 / (t : ℝ) := by
  refine le_trans ?_ (P.prob_candidate_pair_same_bin x y hc hl)
  rw [law, prob_join]
  conv => rhs; rw [prob]
  apply mean_mono
  intro ω
  by_cases hb : ω.1.1 (P.classOf x) = ω.1.1 (P.classOf y)
  · have hp := L.cond_prob_pair_le ω x y
    by_cases hcand : P.candidate ω x ∧ P.candidate ω y <;> simpa [hb, hcand] using hp
  · simp [hb]

theorem prob_picked_pair (x y : Fin n) (hc : P.classOf x ≠ P.classOf y) (hl : P.label x ≠ P.label y) :
    L.law.prob (fun ω => picked (P := P) ω x ∧ picked (P := P) ω y) ≤
      P.rate ^ 2 * rate ^ 2 + P.rate ^ 2 / (t : ℝ) := by
  let event (ω : CandidateProcess.Outcome n c k t) := P.candidate ω x ∧ P.candidate ω y
  let same (ω : CandidateProcess.Outcome n c k t) := ω.1.1 (P.classOf x) = ω.1.1 (P.classOf y)
  have hbnd :
      L.law.prob (fun ω => picked (P := P) ω x ∧ picked (P := P) ω y) ≤
        rate ^ 2 * P.law.prob event + P.law.prob (fun ω => same ω ∧ event ω) := by
    rw [law, prob_join]
    simp only [prob]
    rw [← mean_mul_left, ← mean_add]
    apply mean_mono
    intro ω
    by_cases hb : same ω
    · have hp := L.cond_prob_pair_le ω x y
      by_cases he : event ω <;>
        simp only [event, same, prob, he, hb, true_and, if_true, if_false, mul_one, mul_zero,
          add_zero] at hp ⊢
      · exact hp.trans (le_add_of_nonneg_left (sq_nonneg rate))
      · exact hp
    · have hx := L.cond_prob_pair_diff_bin ω x y hb
      by_cases h₁ : x ∈ P.survivors cap ω (P.classOf x) <;>
        by_cases h₂ : y ∈ P.survivors cap ω (P.classOf y)
      · have he : event ω := ⟨((P.mem_survivors cap ω _ x).1 h₁).2.2,
          ((P.mem_survivors cap ω _ y).1 h₂).2.2⟩
        simpa only [h₁, h₂, he, hb, prob, if_true, false_and, if_false, mul_one, add_zero,
          pow_two] using hx.le
      all_goals
        have hzero : (L.condLaw ω).prob (fun a =>
            picked (P := P) ⟨ω,a⟩ x ∧ picked (P := P) ⟨ω,a⟩ y) = 0 := by
          simpa [h₁, h₂] using hx
        simp only [prob] at hzero
        simp only [hzero, hb, false_and, if_false, add_zero]
        split_ifs <;> positivity
  apply hbnd.trans
  rw [mul_comm (P.rate ^ 2) (rate ^ 2)]
  exact add_le_add (mul_le_mul_of_nonneg_left (P.prob_candidate_pair_of_label x y hl)
    (sq_nonneg rate)) (P.prob_candidate_pair_same_bin x y hc hl)

noncomputable def ofBounds (P : CandidateProcess n c k t) (D : Digraph (Fin n))
    (hD : IsOriented D) (cap : ℕ) (rate : ℝ) (hrate : 0 ≤ rate)
    (hbound : ∀ m : ℕ, 0 < m → m ≤ cap → rate ≤ Real.log (1 + (m : ℝ)) / (12 * (m : ℝ))) :
    LowProcess P D cap rate where
  samples ω i := (exists_label_ordered_sample D hD P.label (P.survivors cap ω i)
    (P.survivors_label_injective cap ω i) rate hrate (fun h => by
      simpa only [add_comm (1 : ℝ)] using hbound _ h (P.survivors_card cap ω i))).some

end LowProcess
end QuasiKernelBounds



