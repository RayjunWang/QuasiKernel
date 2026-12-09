import QuasiKernelBounds.SamplerBins

set_option autoImplicit false

namespace QuasiKernelBounds

open FiniteLaw
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- Candidate sampling with one optional proposal per class and label. -/
structure CandidateProcess (n c k t : ℕ) where
  classOf : Fin n → Fin c
  label : Fin n → Fin k
  allowed : Fin n → Prop
  p : ℝ
  p_nonneg : 0 ≤ p
  bins_pos : 0 < t
  bucket_bound : ∀ u : Fin c × Fin k,
    (Nat.card {v : Fin n // (classOf v, label v) = u ∧ allowed v} : ℝ) * p ≤ 1

namespace CandidateProcess

variable {n c k t : ℕ} (P : CandidateProcess n c k t)

abbrev Outcome (n c k t : ℕ) :=
  ClassLabelBins c k t × ((Fin c × Fin k) → Option (Fin n))

def key (x : Fin n) : Fin c × Fin k := (P.classOf x, P.label x)

noncomputable def bucket (u : Fin c × Fin k) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun v => P.key v = u ∧ P.allowed v

theorem mem_bucket (x : Fin n) (u : Fin c × Fin k) :
    x ∈ P.bucket u ↔ P.key x = u ∧ P.allowed x := by
  classical
  simp [bucket]

noncomputable def proposalLaw (u : Fin c × Fin k) : FiniteLaw (Option (Fin n)) :=
  chooseOption (P.bucket u) P.p P.p_nonneg <| by
    convert P.bucket_bound u using 2
    exact_mod_cast (Nat.card_eq_fintype_card (α := P.bucket u) |>.trans
      (Fintype.card_coe (P.bucket u))).symm.trans
        (Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) (by simp [mem_bucket, key])))

noncomputable def law : FiniteLaw (Outcome n c k t) :=
  tensor (classLabelBinLaw c k t P.bins_pos) (product P.proposalLaw)

def candidate (ω : Outcome n c k t) (x : Fin n) : Prop :=
  (ω.1.1 (P.classOf x) = ω.1.2 (P.label x)) ∧ ω.2 (P.key x) = some x

theorem proposal_prob (x : Fin n) :
    (P.proposalLaw (P.key x)).prob (fun a => a = some x) =
      if P.allowed x then P.p else 0 := by
  classical
  unfold proposalLaw
  rw [prob_chooseOption_some]
  simp [mem_bucket]

noncomputable def rate : ℝ := P.p / (t : ℝ)

theorem rate_nonneg : 0 ≤ P.rate := div_nonneg P.p_nonneg (by positivity)

theorem prob_candidate (x : Fin n) :
    P.law.prob (fun ω => P.candidate ω x) = if P.allowed x then P.rate else 0 := by
  classical
  simp only [law, candidate]
  calc
    _ = ((classLabelBinLaw c k t P.bins_pos).prob (fun ω => ω.1 (P.classOf x) = ω.2 (P.label x))) *
          ((product P.proposalLaw).prob (fun ω => ω (P.key x) = some x)) :=
      prob_tensor_and (classLabelBinLaw c k t P.bins_pos) (product P.proposalLaw) _ _
    _ = _ := by
      rw [match_bin_prob, prob_product_one _ (P.key x) (fun a => a = some x), proposal_prob]
      split_ifs <;> simp [rate, div_eq_mul_inv, mul_comm]

theorem prob_pair_distinct_label (x y : Fin n) (hxy : P.label x ≠ P.label y)
    (E : ClassLabelBins c k t → Prop) :
    P.law.prob (fun ω => E ω.1 ∧ P.candidate ω x ∧ P.candidate ω y) =
      (classLabelBinLaw c k t P.bins_pos).prob (fun ω =>
        E ω ∧ ω.1 (P.classOf x) = ω.2 (P.label x) ∧
          ω.1 (P.classOf y) = ω.2 (P.label y)) *
      (if P.allowed x then P.p else 0) * (if P.allowed y then P.p else 0) := by
  classical
  have hkey : P.key x ≠ P.key y := fun h => hxy (congrArg Prod.snd h)
  unfold law
  calc
    _ = ((classLabelBinLaw c k t P.bins_pos).prob (fun ω =>
          E ω ∧ ω.1 (P.classOf x) = ω.2 (P.label x) ∧
            ω.1 (P.classOf y) = ω.2 (P.label y))) * ((product P.proposalLaw).prob
        (fun ω => ω (P.key x) = some x ∧ ω (P.key y) = some y)) := by
      rw [← prob_tensor_and]
      apply prob_congr
      intro ω
      simp only [candidate]
      tauto
    _ = _ := by
      rw [prob_product_two _ hkey (fun a => a = some x) (fun a => a = some y),
        proposal_prob, proposal_prob]
      ring

theorem prob_candidate_pair_of_label (x y : Fin n) (hxy : P.label x ≠ P.label y) :
    P.law.prob (fun ω => P.candidate ω x ∧ P.candidate ω y) ≤ P.rate ^ 2 := by
  classical
  have h := P.prob_pair_distinct_label x y hxy (fun _ => True)
  simp only [true_and] at h
  rw [h, match_two_bins_prob _ _ _ hxy]
  by_cases hx : P.allowed x <;> by_cases hy : P.allowed y <;> simp [hx, hy, rate] <;>
    first | positivity | (apply le_of_eq; ring)

theorem prob_candidate_pair_same_bin (x y : Fin n) (hc : P.classOf x ≠ P.classOf y)
    (hl : P.label x ≠ P.label y) :
    P.law.prob (fun ω => ω.1.1 (P.classOf x) = ω.1.1 (P.classOf y) ∧
      P.candidate ω x ∧ P.candidate ω y) ≤ P.rate ^ 2 / (t : ℝ) := by
  classical
  rw [P.prob_pair_distinct_label x y hl (fun ω => ω.1 (P.classOf x) = ω.1 (P.classOf y))]
  have h : (fun ω : ClassLabelBins c k t =>
      ω.1 (P.classOf x) = ω.1 (P.classOf y) ∧
      ω.1 (P.classOf x) = ω.2 (P.label x) ∧ ω.1 (P.classOf y) = ω.2 (P.label y)) =
      (fun ω => ω.1 (P.classOf x) = ω.2 (P.label x) ∧ ω.1 (P.classOf y) = ω.2 (P.label y) ∧
        ω.1 (P.classOf x) = ω.1 (P.classOf y)) := funext fun _ => propext (by tauto)
  rw [h, match_two_same_bin_prob _ hc hl]
  by_cases hx : P.allowed x <;> by_cases hy : P.allowed y <;>
    simp [hx, hy, rate] <;> first | positivity | (apply le_of_eq; ring)

theorem prob_candidate_pair_of_class (x y : Fin n) (hxy : x ≠ y)
    (hc : P.classOf x = P.classOf y) :
    P.law.prob (fun ω => P.candidate ω x ∧ P.candidate ω y) ≤ P.rate ^ 2 := by
  by_cases hl : P.label x = P.label y
  · have hk : P.key x = P.key y := Prod.ext hc hl
    have he : (fun ω => P.candidate ω x ∧ P.candidate ω y) =
        (fun _ => False) := funext fun ω => propext <| by
      refine ⟨fun h => hxy ?_, False.elim⟩
      have h₁ := (h.1).2
      have h₂ := (h.2).2
      rw [hk, h₂] at h₁
      exact (Option.some.inj h₁).symm
    rw [he, prob_false]
    positivity
  · exact P.prob_candidate_pair_of_label x y hl

noncomputable def candidates (ω : Outcome n c k t) (i : Fin c) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun x => P.classOf x = i ∧ P.candidate ω x

theorem mem_candidates (ω : Outcome n c k t) (i : Fin c) (x : Fin n) :
    x ∈ P.candidates ω i ↔ P.classOf x = i ∧ P.candidate ω x := by
  classical
  simp [candidates]

noncomputable def survivors (cap : ℕ) (ω : Outcome n c k t) (i : Fin c) : Finset (Fin n) :=
  if (P.candidates ω i).card ≤ cap then P.candidates ω i else ∅

theorem mem_survivors (cap : ℕ) (ω : Outcome n c k t) (i : Fin c) (x : Fin n) :
    x ∈ P.survivors cap ω i ↔
      (P.candidates ω i).card ≤ cap ∧ P.classOf x = i ∧ P.candidate ω x := by
  unfold survivors
  split_ifs <;> simp [mem_candidates, *]

theorem survivors_card (cap : ℕ) (ω : Outcome n c k t) (i : Fin c) :
    (P.survivors cap ω i).card ≤ cap := by
  unfold survivors
  split_ifs <;> simp [*]

theorem survivors_label_injective (cap : ℕ) (ω : Outcome n c k t) (i : Fin c) :
    Set.InjOn P.label (P.survivors cap ω i) := by
  intro x hx y hy hl
  have h₁ := (P.mem_survivors cap ω i x).mp hx
  have h₂ := (P.mem_survivors cap ω i y).mp hy
  have hk : P.key x = P.key y := Prod.ext (h₁.2.1.trans h₂.2.1.symm) hl
  exact Option.some.inj (h₁.2.2.2.symm.trans (hk ▸ h₂.2.2.2))

end CandidateProcess
end QuasiKernelBounds


