import QuasiKernelBounds.SamplerHeavy
import QuasiKernelBounds.SamplerThinning

set_option autoImplicit false

namespace QuasiKernelBounds

open FiniteLaw

/-- The tagged sample before its vertex marginals are calibrated by thinning. -/
structure TagRawSample {n k c : ℕ} (classOf : Fin n → Fin c) (label : Fin n → Fin k)
    (high : Fin n → Prop) (q eta xi : ℝ) where
  Outcome : Type
  finiteOutcome : Fintype Outcome
  law : ClassLabelTags c k → @FiniteLaw Outcome finiteOutcome
  picked : ClassLabelTags c k → Outcome → Finset (Fin n)
  block : ClassLabelTags c k → Outcome → Fin k → Fin k
  q_nonneg : 0 ≤ q
  support : ∀ τ ω x, 0 < (law τ).mass ω → x ∈ picked τ ω →
    tagMatch classOf label high τ x
  marginal_lower : ∀ τ x, tagMatch classOf label high τ x →
    4 * q ≤ (law τ).prob (fun ω => x ∈ picked τ ω)
  pair_relative : ∀ τ x y, classOf x ≠ classOf y → label x ≠ label y →
    (law τ).prob (fun ω => x ∈ picked τ ω ∧ y ∈ picked τ ω) ≤
      (1 + eta) * (law τ).prob (fun ω => x ∈ picked τ ω) *
        (law τ).prob (fun ω => y ∈ picked τ ω)
  pair_same_relative : ∀ τ x y, classOf x ≠ classOf y → label x ≠ label y →
    (law τ).prob (fun ω => x ∈ picked τ ω ∧ y ∈ picked τ ω ∧ block τ ω (label x) = block τ ω (label y)) ≤
      xi * (law τ).prob (fun ω => x ∈ picked τ ω) *
        (law τ).prob (fun ω => y ∈ picked τ ω)

namespace TagRawSample

variable {n k c : ℕ} {classOf : Fin n → Fin c} {label : Fin n → Fin k}
    {high : Fin n → Prop} {q eta xi : ℝ}
    (P : TagRawSample classOf label high q eta xi)

instance : Fintype P.Outcome := P.finiteOutcome

noncomputable def marginal (τ : ClassLabelTags c k) (x : Fin n) : ℝ :=
  (P.law τ).prob (fun ω => x ∈ P.picked τ ω)

noncomputable def rate (τ : ClassLabelTags c k) (x : Fin n) : ℝ := by
  classical
  exact if tagMatch classOf label high τ x then 4 * q / P.marginal τ x else 0

include P in
private theorem desired_nonneg : 0 ≤ 4 * q := mul_nonneg (by norm_num) P.q_nonneg

private theorem rate_nonneg (τ : ClassLabelTags c k) (x : Fin n) : 0 ≤ P.rate τ x := by
  classical
  by_cases hx : tagMatch classOf label high τ x
  · simpa [rate,hx] using
      (ratio_mul_eq_of_le P.desired_nonneg (P.marginal_lower τ x hx)).1
  · simp [rate,hx]

private theorem rate_le_one (τ : ClassLabelTags c k) (x : Fin n) : P.rate τ x ≤ 1 := by
  classical
  by_cases hx : tagMatch classOf label high τ x
  · simpa [rate,hx] using
      (ratio_mul_eq_of_le P.desired_nonneg (P.marginal_lower τ x hx)).2.1
  · simp [rate,hx]

open scoped Classical in
private theorem rate_mul_marginal (τ : ClassLabelTags c k) (x : Fin n) :
    P.rate τ x * P.marginal τ x = if tagMatch classOf label high τ x then 4*q else 0 := by
  classical
  by_cases hx : tagMatch classOf label high τ x
  · simpa [rate,hx] using
      (ratio_mul_eq_of_le P.desired_nonneg (P.marginal_lower τ x hx)).2.2
  · simp [rate,hx]

abbrev CalibratedOutcome :=
  Σ _ : ClassLabelTags c k, Σ _ : P.Outcome, Fin n → Bool

noncomputable def conditionalLaw (τ : ClassLabelTags c k) :
    FiniteLaw (Σ _ : P.Outcome, Fin n → Bool) :=
  (P.law τ).thinning (P.rate τ) (P.rate_nonneg τ) (P.rate_le_one τ)

noncomputable def calibratedLaw : FiniteLaw P.CalibratedOutcome :=
  (classLabelTagLaw c k).join P.conditionalLaw

def calibratedPick (ω : P.CalibratedOutcome) : Finset (Fin n) :=
  thinned (P.picked ω.1) ω.2

theorem calibratedSubset (ω : P.CalibratedOutcome) :
    P.calibratedPick ω ⊆ P.picked ω.1 ω.2.1 :=
  thinned_subset (P.picked ω.1) ω.2

theorem calibratedRawPos (ω : P.CalibratedOutcome) (hω : 0 < P.calibratedLaw.mass ω) :
    0 < (P.law ω.1).mass ω.2.1 := by
  by_contra! hn
  have hz := le_antisymm hn ((P.law ω.1).nonneg ω.2.1)
  unfold calibratedLaw conditionalLaw thinning join at hω
  simp only [hz,zero_mul,mul_zero,lt_self_iff_false] at hω

theorem calibratedLaw_mean_projection (stat : ClassLabelTags c k → P.Outcome → ℝ) :
    P.calibratedLaw.mean (fun ω => stat ω.1 ω.2.1) =
      (classLabelTagLaw c k).mean (fun τ => (P.law τ).mean (stat τ)) := by
  rw [calibratedLaw, mean_join]
  apply mean_congr
  intro τ _
  exact mean_thinning_fst (P.law τ) (P.rate τ) (P.rate_nonneg τ) (P.rate_le_one τ) (stat τ)

theorem calibratedMarginal (x : Fin n) :
    P.calibratedLaw.prob (fun ω => x ∈ P.calibratedPick ω) = q := by
  classical
  rw [calibratedLaw, prob_join]
  have hc (τ : ClassLabelTags c k) :
      (P.conditionalLaw τ).prob (fun ω => x ∈ thinned (P.picked τ) ω) =
        if tagMatch classOf label high τ x then 4*q else 0 := by
    have h := prob_thinning_one (P.law τ) (P.rate τ) (P.rate_nonneg τ) (P.rate_le_one τ)
      (P.picked τ) x (fun _ => True)
    simp only [true_and] at h
    exact h.trans (P.rate_mul_marginal τ x)
  change (classLabelTagLaw c k).mean (fun τ =>
    (P.conditionalLaw τ).prob (fun ω => x ∈ thinned (P.picked τ) ω)) = q
  simp_rw [hc]
  have h (τ : ClassLabelTags c k) :
      (if tagMatch classOf label high τ x then 4*q else 0) =
        (4*q) * (if tagMatch classOf label high τ x then 1 else 0) := by
    split_ifs <;> simp
  simp_rw [h]
  rw [mean_mul_left, ← prob, prob_tagMatch]
  ring

private theorem calibratedPairBound {x y : Fin n} (hc : classOf x ≠ classOf y)
    (hl : label x ≠ label y) (A : ℝ) (event : ClassLabelTags c k → P.Outcome → Prop)
    (hraw : ∀ τ, (P.law τ).prob (fun ω => event τ ω ∧ x ∈ P.picked τ ω ∧ y ∈ P.picked τ ω) ≤
      A * P.marginal τ x * P.marginal τ y) :
    P.calibratedLaw.prob (fun ω => event ω.1 ω.2.1 ∧ x ∈ P.calibratedPick ω ∧
      y ∈ P.calibratedPick ω) ≤ A * q^2 := by
  classical
  have hxy : x ≠ y := fun h => hc (congrArg classOf h)
  let law := classLabelTagLaw c k
  let both (τ : ClassLabelTags c k) := tagMatch classOf label high τ x ∧ tagMatch classOf label high τ y
  rw [calibratedLaw, prob_join]
  change law.mean (fun τ => (P.conditionalLaw τ).prob (fun ω =>
    event τ ω.1 ∧ x ∈ thinned (P.picked τ) ω ∧ y ∈ thinned (P.picked τ) ω)) ≤ A*q^2
  have hpoint (τ : ClassLabelTags c k) :
      (P.conditionalLaw τ).prob (fun ω =>
        event τ ω.1 ∧ x ∈ thinned (P.picked τ) ω ∧ y ∈ thinned (P.picked τ) ω) ≤
      A*(4*q)^2 * (if both τ then 1 else 0) := by
    calc
      _ = P.rate τ x * P.rate τ y *
          (P.law τ).prob (fun ω => event τ ω ∧ x ∈ P.picked τ ω ∧ y ∈ P.picked τ ω) :=
        prob_thinning_two (P.law τ) (P.rate τ) (P.rate_nonneg τ) (P.rate_le_one τ)
          (P.picked τ) hxy (event τ)
      _ ≤ P.rate τ x * P.rate τ y * (A * P.marginal τ x * P.marginal τ y) :=
        mul_le_mul_of_nonneg_left (hraw τ) (mul_nonneg (P.rate_nonneg τ x) (P.rate_nonneg τ y))
      _ = A * (P.rate τ x * P.marginal τ x) * (P.rate τ y * P.marginal τ y) := by ring
      _ = _ := by
        rw [P.rate_mul_marginal, P.rate_mul_marginal]
        unfold both
        by_cases hx : tagMatch classOf label high τ x <;>
          by_cases hy : tagMatch classOf label high τ y <;> simp [hx,hy] <;> ring
  refine (law.mean_mono hpoint).trans_eq ?_
  rw [mean_mul_left]
  have htags : law.mean (fun τ => if both τ then (1:ℝ) else 0) =
      law.prob (fun τ => tagMatch classOf label high τ x ∧ tagMatch classOf label high τ y) := by
    unfold prob
    apply mean_congr
    intro τ _
    by_cases h : both τ
    · have hh : tagMatch classOf label high τ x ∧ tagMatch classOf label high τ y := h
      rw [if_pos h,if_pos hh]
    · have hh : ¬ (tagMatch classOf label high τ x ∧ tagMatch classOf label high τ y) := h
      rw [if_neg h,if_neg hh]
  rw [htags, show law = classLabelTagLaw c k from rfl,
    prob_tagMatch_pair classOf label high x y hc hl]
  ring

theorem calibratedPair {x y : Fin n} (hc : classOf x ≠ classOf y) (hl : label x ≠ label y) :
    P.calibratedLaw.prob (fun ω => x ∈ P.calibratedPick ω ∧ y ∈ P.calibratedPick ω) ≤
      (1+eta)*q^2 := by
  simpa only [true_and] using P.calibratedPairBound hc hl (1+eta) (fun _ _ => True)
    (fun τ => by simpa only [true_and,marginal] using P.pair_relative τ x y hc hl)

theorem calibratedSamePair {x y : Fin n} (hc : classOf x ≠ classOf y) (hl : label x ≠ label y) :
    P.calibratedLaw.prob (fun ω => x ∈ P.calibratedPick ω ∧ y ∈ P.calibratedPick ω ∧
      P.block ω.1 ω.2.1 (label x) = P.block ω.1 ω.2.1 (label y)) ≤ xi*q^2 := by
  let event (τ : ClassLabelTags c k) (ω : P.Outcome) := P.block τ ω (label x) = P.block τ ω (label y)
  have heq (τ : ClassLabelTags c k) :
      (fun ω => event τ ω ∧ x ∈ P.picked τ ω ∧ y ∈ P.picked τ ω) =
        (fun ω => x ∈ P.picked τ ω ∧ y ∈ P.picked τ ω ∧ event τ ω) := by
    funext ω
    exact propext (by tauto)
  have heq' :
      (fun ω : P.CalibratedOutcome => event ω.1 ω.2.1 ∧ x ∈ P.calibratedPick ω ∧
        y ∈ P.calibratedPick ω) =
        (fun ω => x ∈ P.calibratedPick ω ∧ y ∈ P.calibratedPick ω ∧ event ω.1 ω.2.1) := by
    funext ω
    exact propext (by tauto)
  have hh := P.calibratedPairBound hc hl xi event (fun τ => by
    rw [heq τ]
    exact P.pair_same_relative τ x y hc hl)
  rw [heq'] at hh
  exact hh

end TagRawSample
end QuasiKernelBounds
