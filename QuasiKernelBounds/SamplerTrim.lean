import QuasiKernelBounds.SamplerCandidates

set_option autoImplicit false

namespace QuasiKernelBounds

open FiniteLaw
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace CandidateProcess

variable {n c k t : ℕ} (P : CandidateProcess n c k t)

private noncomputable def classVertices (i : Fin c) : Finset (Fin n) :=
  Finset.univ.filter fun v => P.classOf v = i

/-- An indicator-weighted count charges every member of the candidate's class
to its joint candidate probability. -/
private theorem mean_candidate_count (x : Fin n) :
    P.law.mean (fun ω => if P.candidate ω x then
      ((P.candidates ω (P.classOf x)).card : ℝ) else 0) =
      ∑ y ∈ P.classVertices (P.classOf x),
        P.law.prob (fun ω => P.candidate ω x ∧ P.candidate ω y) := by
  classical
  calc
    _ = P.law.mean (fun ω => ∑ y ∈ P.classVertices (P.classOf x),
        if P.candidate ω x ∧ P.candidate ω y then (1 : ℝ) else 0) := by
      apply mean_congr
      intro ω _
      by_cases h : P.candidate ω x
      · simp only [h, true_and, if_true, ← Finset.sum_filter]
        have hs : (P.classVertices (P.classOf x)).filter (P.candidate ω) =
            P.candidates ω (P.classOf x) := by
          ext y
          simp [classVertices, mem_candidates]
        simp [hs]
      · simp [h]
    _ = _ := by
      rw [mean_finset_sum]
      apply Finset.sum_congr rfl
      intro y _
      simp only [prob]
      apply mean_congr
      intro ω _
      by_cases h : P.candidate ω x ∧ P.candidate ω y <;> simp [h]

private theorem mean_candidate_count_le (x : Fin n) {D : ℕ}
    (hD : (P.classVertices (P.classOf x)).card ≤ D) :
    P.law.mean (fun ω => if P.candidate ω x then
      ((P.candidates ω (P.classOf x)).card : ℝ) else 0) ≤ P.rate * (1 + D * P.rate) := by
  classical
  rw [P.mean_candidate_count x]
  let A := P.classVertices (P.classOf x)
  have hx : x ∈ A := by simp [A, classVertices]
  rw [← Finset.sum_erase_add _ _ hx]
  have hb : (∑ y ∈ A.erase x, P.law.prob (fun ω => P.candidate ω x ∧ P.candidate ω y)) ≤
      ∑ _y ∈ A.erase x, P.rate ^ 2 := by
    apply Finset.sum_le_sum
    intro y hy
    have h' := Finset.mem_erase.mp hy
    apply P.prob_candidate_pair_of_class x y h'.1.symm
    simpa only [A, classVertices, Finset.mem_filter, Finset.mem_univ, true_and, eq_comm] using h'.2
  have hsingle : P.law.prob (fun ω => P.candidate ω x ∧ P.candidate ω x) ≤ P.rate := by
    simp only [and_self, P.prob_candidate]
    split_ifs <;> simp [P.rate_nonneg]
  apply (add_le_add hb hsingle).trans
  simp only [Finset.sum_const, nsmul_eq_mul]
  have hcard : ((A.erase x).card : ℝ) ≤ D := by
    exact_mod_cast (Finset.card_le_card (Finset.erase_subset x A)).trans hD
  have hmul := mul_le_mul_of_nonneg_right hcard (sq_nonneg P.rate)
  nlinarith only [hmul]

private theorem candidate_partition (x : Fin n) (cap : ℕ) :
    P.law.prob (fun ω => x ∈ P.survivors cap ω (P.classOf x)) +
        P.law.prob (fun ω => P.candidate ω x ∧ cap < (P.candidates ω (P.classOf x)).card) =
      P.law.prob (fun ω => P.candidate ω x) := by
  classical
  simp only [prob, ← mean_add]
  apply mean_congr
  intro ω _
  by_cases h : P.candidate ω x
  · by_cases hcap : (P.candidates ω (P.classOf x)).card ≤ cap
    · simp [P.mem_survivors, h, hcap, not_lt_of_ge hcap]
    · simp [P.mem_survivors, h, hcap, lt_of_not_ge hcap]
  · simp [P.mem_survivors, h]

/-- A Markov bound on the loss from imposing the class size cap. -/
theorem prob_survives_ge (x : Fin n) (hx : P.allowed x) {D cap : ℕ} (hcap : 0 < cap)
    (hD : (Finset.univ.filter fun v => P.classOf v = P.classOf x).card ≤ D)
    {beta : ℝ} (hsize : 1 + D * P.rate ≤ beta * (cap : ℝ)) :
    (1 - beta) * P.rate ≤ P.law.prob (fun ω => x ∈ P.survivors cap ω (P.classOf x)) := by
  classical
  let f (ω : Outcome n c k t) : ℝ :=
    if P.candidate ω x then (P.candidates ω (P.classOf x)).card else 0
  have hf (ω : Outcome n c k t) : 0 ≤ f ω := by unfold f; positivity
  have hcapr : (0 : ℝ) < cap := by positivity
  have hloss :
      P.law.prob (fun ω => P.candidate ω x ∧ cap < (P.candidates ω (P.classOf x)).card) ≤
        beta * P.rate := calc
    _ ≤ P.law.prob (fun ω => (cap : ℝ) ≤ f ω) := by
      apply prob_mono
      intro ω hω
      simp only [f, hω.1, if_true]
      exact_mod_cast hω.2.le
    _ ≤ P.law.mean f / cap := P.law.prob_markov hf hcapr
    _ ≤ beta * P.rate := by
      apply (div_le_iff₀ hcapr).2
      apply (P.mean_candidate_count_le x hD).trans
      calc
        _ ≤ P.rate * (beta * (cap : ℝ)) := mul_le_mul_of_nonneg_left hsize P.rate_nonneg
        _ = _ := by ring
  have hs := P.candidate_partition x cap
  rw [P.prob_candidate x, if_pos hx] at hs
  linarith

end CandidateProcess

end QuasiKernelBounds

