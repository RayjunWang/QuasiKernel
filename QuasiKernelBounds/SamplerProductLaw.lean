import QuasiKernelBounds.SamplerLaw
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false

namespace QuasiKernelBounds.FiniteLaw

open scoped BigOperators

variable {Ω Υ : Type*} [Fintype Ω] [Fintype Υ]

theorem mean_finset_sum {I : Type*} (law : FiniteLaw Ω) (S : Finset I) (f : I → Ω → ℝ) :
    law.mean (fun ω => ∑ i ∈ S, f i ω) = ∑ i ∈ S, law.mean (f i) := by
  unfold mean
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

theorem prob_join {X : Ω → Type*} [∀ ω, Fintype (X ω)] (law : FiniteLaw Ω)
    (next : ∀ ω, FiniteLaw (X ω)) (event : (Σ ω, X ω) → Prop) :
    (law.join next).prob event = law.mean (fun ω => (next ω).prob fun x => event ⟨ω, x⟩) := by
  classical
  simp_rw [prob]
  exact law.mean_join next _

theorem prob_map (law : FiniteLaw Ω) (f : Ω → Υ) (event : Υ → Prop) :
    (law.map f).prob event = law.prob (fun x => event (f x)) := by
  classical
  simp_rw [prob]
  exact law.mean_map f _

/-- The product of two finite probability laws. -/
def tensor (law : FiniteLaw Ω) (other : FiniteLaw Υ) : FiniteLaw (Ω × Υ) where
  mass := fun x => law.mass x.1 * other.mass x.2
  nonneg := fun x => mul_nonneg (law.nonneg x.1) (other.nonneg x.2)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, other.sum_one, mul_one]
    exact law.sum_one

theorem mean_tensor (law : FiniteLaw Ω) (other : FiniteLaw Υ) (f : Ω × Υ → ℝ) :
    (law.tensor other).mean f = law.mean (fun x => other.mean (fun y => f (x, y))) := by
  rw [mean, Fintype.sum_prod_type]
  simp_rw [tensor, mul_assoc, ← Finset.mul_sum]
  rfl

theorem prob_tensor (law : FiniteLaw Ω) (other : FiniteLaw Υ) (event : Ω × Υ → Prop) :
    (law.tensor other).prob event = law.mean (fun x => other.prob (fun y => event (x, y))) := by
  classical
  simp only [prob]
  exact law.mean_tensor other _

theorem prob_tensor_and (law : FiniteLaw Ω) (other : FiniteLaw Υ) (a : Ω → Prop)
    (b : Υ → Prop) :
    (law.tensor other).prob (fun p => a p.1 ∧ b p.2) = law.prob a * other.prob b := by
  classical
  rw [prob_tensor]
  change law.mean (fun x => other.prob (fun y => a x ∧ b y)) =
    law.mean (fun x => if a x then 1 else 0) * other.prob b
  rw [mul_comm, ← law.mean_mul_left]
  apply law.mean_congr
  intro x _
  by_cases hx : a x
  · simp only [hx, true_and]
    simp
  · simp only [hx, false_and, if_false, mul_zero]
    simp [prob]

@[simp] theorem prob_true (law : FiniteLaw Ω) : law.prob (fun _ => True) = 1 := by
  simp [prob]

@[simp] theorem prob_false (law : FiniteLaw Ω) : law.prob (fun _ => False) = 0 := by
  simp [prob]

theorem prob_markov (law : FiniteLaw Ω) {f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω)
    {a : ℝ} (ha : 0 < a) : law.prob (fun ω => a ≤ f ω) ≤ law.mean f / a := by
  classical
  apply (le_div_iff₀ ha).2
  rw [mul_comm, prob, ← law.mean_mul_left]
  apply law.mean_mono
  intro ω
  by_cases h : a ≤ f ω
  · simpa [h] using h
  · simpa [h] using hf ω

/-- Draw independent coordinates with the indicated individual laws. -/
def product {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*} [∀ i, Fintype (X i)]
    (law : ∀ i, FiniteLaw (X i)) : FiniteLaw (∀ i, X i) where
  mass := fun x => ∏ i, (law i).mass (x i)
  nonneg := fun x => Finset.prod_nonneg fun i _ => (law i).nonneg _
  sum_one := by
    rw [← Fintype.prod_sum]
    simp_rw [FiniteLaw.sum_one]
    simp

/-- A coordinatewise event has the product of its separate probabilities. -/
theorem prob_product {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*} [∀ i, Fintype (X i)]
    (law : ∀ i, FiniteLaw (X i)) (event : ∀ i, X i → Prop) :
    (product law).prob (fun x => ∀ i, event i (x i)) = ∏ i, (law i).prob (event i) := by
  classical
  simp_rw [prob, mean, Fintype.prod_sum, product]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.prod_mul_distrib]
  congr 1
  by_cases h : ∀ i, event i (x i)
  · simp [h]
  · push_neg at h
    obtain ⟨i, hi⟩ := h
    have hn : ¬ ∀ j, event j (x j) := fun hall => hi (hall i)
    rw [if_neg hn]
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm

theorem prob_product_one {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X]
    (law : I → FiniteLaw X) (i : I) (p : X → Prop) :
    (product law).prob (fun x => p (x i)) = (law i).prob p := by
  classical
  let e (j : I) (x : X) : Prop := if j = i then p x else True
  have h (x : I → X) : p (x i) ↔ ∀ j, e j (x j) := by
    constructor
    · intro hx j
      by_cases hj : j = i
      · subst j; simpa [e] using hx
      · simp [e, hj]
    · intro h
      simpa [e] using h i
  rw [(product law).prob_congr (fun x _ => h x), prob_product]
  rw [Finset.prod_eq_single i (fun j _ hj => by simp [e, hj]) (by simp)]
  simp [e]

theorem prob_product_two {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X]
    (law : I → FiniteLaw X) {i j : I} (hij : i ≠ j) (p q : X → Prop) :
    (product law).prob (fun x => p (x i) ∧ q (x j)) = (law i).prob p * (law j).prob q := by
  classical
  let e (a : I) (x : X) : Prop := if a = i then p x else if a = j then q x else True
  have h (x : I → X) : p (x i) ∧ q (x j) ↔ ∀ a, e a (x a) := by
    constructor
    · rintro ⟨hp,hq⟩ a
      by_cases hi : a = i
      · subst a; simpa [e] using hp
      · by_cases hj : a = j
        · subst a; simpa [e, hi] using hq
        · simp [e, hi, hj]
    · intro hs
      exact ⟨by simpa [e] using hs i, by simpa [e, hij.symm] using hs j⟩
  rw [(product law).prob_congr (fun x _ => h x), prob_product]
  have hsub : ({i, j} : Finset I) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.prod_subset hsub (fun k _ hk => by
    have hki : k ≠ i := fun hh => hk (by simp [hh])
    have hkj : k ≠ j := fun hh => hk (by simp [hh])
    simp [e, hki, hkj])]
  simp [e, hij, hij.symm]

/-- A Bernoulli draw with a given real probability of true. -/
def coin (p : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1) : FiniteLaw Bool where
  mass := fun b => if b then p else 1 - p
  nonneg := fun b => by cases b <;> simp [hp, hq]
  sum_one := by
    simp [Fintype.sum_bool]

@[simp] theorem prob_coin_true (p : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1) :
    (coin p hp hq).prob (fun b => b = true) = p := by
  classical
  simp [prob, mean, coin, Fintype.sum_bool]

theorem prob_uniform_eq [Nonempty Ω] [DecidableEq Ω] (a : Ω) :
    (uniform : FiniteLaw Ω).prob (fun x => x = a) = 1 / Fintype.card Ω := by
  classical
  rw [prob, uniform_mean]
  rw [Finset.sum_eq_single a]
  · simp
  · intro x _ hx
    simp [hx]
  · simp

end QuasiKernelBounds.FiniteLaw
