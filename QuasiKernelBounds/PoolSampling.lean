import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

set_option autoImplicit false

namespace QuasiKernelBounds.BernoulliSample

open scoped BigOperators

variable {V : Type*}

/-- A seed retains each vertex whose bit is set. -/
def sample (X : Finset V) (seed : V → Bool) : Finset V :=
  X.filter (fun x => seed x = true)

@[simp] theorem mem_sample (X : Finset V) (seed : V → Bool) (x : V) :
    x ∈ sample X seed ↔ x ∈ X ∧ seed x = true :=
  Finset.mem_filter

theorem sample_subset (X : Finset V) (seed : V → Bool) : sample X seed ⊆ X :=
  Finset.filter_subset _ _

variable [Fintype V]

/-- The mass of one bit in the Bernoulli law. -/
def bitMass (p : ℝ) (a : Bool) : ℝ :=
  if a then p else 1 - p

/-- Product probability of a particular seed. -/
def mass (p : ℝ) (seed : V → Bool) : ℝ :=
  ∏ x : V, bitMass p (seed x)

/-- Expectation under the independent Bernoulli law on the vertices. -/
noncomputable def expect (p : ℝ) (f : (V → Bool) → ℝ) : ℝ := by
  classical
  exact ∑ seed, mass p seed * f seed

/-- Probability of an event under the independent Bernoulli law. -/
noncomputable def prob (p : ℝ) (A : (V → Bool) → Prop) : ℝ := by
  classical
  exact expect p (fun seed => if A seed then 1 else 0)

theorem mass_nonneg {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (seed : V → Bool) :
    0 ≤ mass p seed := by
  unfold mass
  apply Finset.prod_nonneg
  intro x _
  unfold bitMass
  split_ifs
  · exact hp₀
  · linarith

theorem expect_mono {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    {f g : (V → Bool) → ℝ} (h : ∀ seed, f seed ≤ g seed) :
    expect p f ≤ expect p g := by
  classical
  unfold expect
  exact Finset.sum_le_sum (fun seed _ => mul_le_mul_of_nonneg_left
    (h seed) (mass_nonneg hp₀ hp₁ seed))

theorem expect_product (p : ℝ) (f : V → Bool → ℝ) :
    expect p (fun seed => ∏ x : V, f x (seed x)) =
      ∏ x : V, ((1 - p) * f x false + p * f x true) := by
  classical
  unfold expect mass
  simp only [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun x b => bitMass p b * f x b)]
  simp [bitMass, add_comm]

theorem expect_const (p c : ℝ) : expect (V := V) p (fun _ => c) = c := by
  classical
  have h₁ : expect (V := V) p (fun _ => 1) = 1 := by
    simpa using expect_product (V := V) p (fun _ _ => 1)
  have hMass : ∑ seed : V → Bool, mass p seed = 1 := by simpa [expect] using h₁
  simp [expect, ← Finset.sum_mul, hMass]

theorem expect_add (p : ℝ) (f g : (V → Bool) → ℝ) :
    expect p (fun s => f s + g s) = expect p f + expect p g := by
  classical
  simp [expect, mul_add, Finset.sum_add_distrib]

theorem expect_sub (p : ℝ) (f g : (V → Bool) → ℝ) :
    expect p (fun s => f s - g s) = expect p f - expect p g := by
  classical
  simp [expect, mul_sub, Finset.sum_sub_distrib]

theorem expect_scale (p c : ℝ) (f : (V → Bool) → ℝ) :
    expect p (fun s => c * f s) = c * expect p f := by
  classical
  unfold expect
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem expect_div (p c : ℝ) (f : (V → Bool) → ℝ) :
    expect p (fun s => f s / c) = expect p f / c := by
  simpa only [div_eq_mul_inv, mul_comm] using expect_scale p c⁻¹ f

theorem expect_sum {ι : Type*} (p : ℝ) (A : Finset ι) (f : ι → (V → Bool) → ℝ) :
    expect p (fun seed => ∑ x ∈ A, f x seed) = ∑ x ∈ A, expect p (f x) := by
  classical
  unfold expect
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

theorem exists_ge_expect {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (f : (V → Bool) → ℝ) :
    ∃ seed, expect p f ≤ f seed := by
  classical
  obtain ⟨seed, _, hseed⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  refine ⟨seed, (expect_mono hp₀ hp₁ (fun r => hseed r (Finset.mem_univ r))).trans ?_⟩
  simp [expect_const]

theorem prob_mono {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {A B : (V → Bool) → Prop}
    (hAB : ∀ seed, A seed → B seed) : prob p A ≤ prob p B := by
  classical
  apply expect_mono hp₀ hp₁
  intro seed
  by_cases hA : A seed
  · simp [hA, hAB seed hA]
  · by_cases hB : B seed <;> simp [hA, hB]

theorem prob_exists_mem_le {ι : Type*} {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (S : Finset ι) (A : ι → (V → Bool) → Prop) :
    prob p (fun seed => ∃ i ∈ S, A i seed) ≤ ∑ i ∈ S, prob p (A i) := by
  classical
  unfold prob
  rw [← expect_sum]
  apply expect_mono hp₀ hp₁
  intro seed
  split_ifs with h
  · obtain ⟨i, hi, hA⟩ := h
    exact (by simp [hA] : (1 : ℝ) ≤ (if A i seed then 1 else 0)).trans
      (Finset.single_le_sum (f := fun j => if A j seed then (1 : ℝ) else 0) (fun j _ => by positivity) hi)
  · exact Finset.sum_nonneg (fun j _ => by positivity)

theorem prob_contains (p : ℝ) (A : Finset V) :
    prob p (fun seed => ∀ x ∈ A, seed x = true) = p ^ A.card := by
  classical
  unfold prob
  have hproduct (seed : V → Bool) :
      (if ∀ x ∈ A, seed x = true then (1 : ℝ) else 0) =
        ∏ x : V, if x ∈ A then (if seed x = true then 1 else 0) else 1 := by
    rw [Finset.prod_ite_mem_eq]
    rw [Finset.prod_ite_zero]
    simp
  let f (x : V) (b : Bool) : ℝ := if x ∈ A then (if b = true then 1 else 0) else 1
  calc
    _ = expect p (fun seed => ∏ x, f x (seed x)) := by
      congr 1
      funext seed
      by_cases h : ∀ x ∈ A, seed x = true
      · have h' := hproduct seed
        simp only [if_pos h] at h' ⊢
        exact h'
      · have h' := hproduct seed
        simp only [if_neg h] at h' ⊢
        exact h'
    _ = ∏ x, ((1 - p) * f x false + p * f x true) := expect_product p f
    _ = ∏ x : V, if x ∈ A then p else 1 := by
      apply Finset.prod_congr rfl
      intro x _
      by_cases hx : x ∈ A <;> simp [f, hx]
    _ = p ^ A.card := by rw [Finset.prod_ite_mem_eq, Finset.prod_const]

theorem expect_card_sample (p : ℝ) (X : Finset V) :
    expect p (fun seed => ((sample X seed).card : ℝ)) = p * X.card := by
  classical
  have hcard (seed : V → Bool) : ((sample X seed).card : ℝ) =
      ∑ x ∈ X, if seed x = true then 1 else 0 := by
    rw [Finset.sum_boole]
    rfl
  simp_rw [hcard, expect_sum]
  calc
    ∑ x ∈ X, expect p (fun seed => if seed x = true then 1 else 0) =
        ∑ _x ∈ X, p := by
      apply Finset.sum_congr rfl
      intro x _
      simpa [prob] using prob_contains p ({x} : Finset V)
    _ = p * X.card := by simp [mul_comm]

theorem expect_sample_power (p t : ℝ) (A : Finset V) :
    expect p (fun seed => t ^ (sample A seed).card) = (1 - p + p * t) ^ A.card := by
  classical
  have hpow (seed : V → Bool) : t ^ (sample A seed).card =
      ∏ x : V, if x ∈ A then (if seed x = true then t else 1) else 1 := by
    rw [Finset.prod_ite_mem_eq, ← Finset.prod_filter, Finset.prod_const]
    rfl
  let f (x : V) (b : Bool) : ℝ := if x ∈ A then (if b = true then t else 1) else 1
  calc
    _ = expect p (fun seed => ∏ x, f x (seed x)) := congrArg (expect p) (funext hpow)
    _ = ∏ x, ((1 - p) * f x false + p * f x true) := expect_product p f
    _ = ∏ x : V, if x ∈ A then (1 - p + p * t) else 1 := by
      apply Finset.prod_congr rfl
      intro x _
      by_cases hx : x ∈ A <;> simp [f, hx]
    _ = (1 - p + p * t) ^ A.card := by rw [Finset.prod_ite_mem_eq, Finset.prod_const]

theorem prob_large_intersection_le {p t r : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (ht : 1 ≤ t) (A : Finset V) :
    prob p (fun seed => r ≤ (sample A seed).card) ≤
      (1 - p + p * t) ^ A.card / Real.rpow t r := by
  classical
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  unfold prob
  apply (le_div_iff₀ (Real.rpow_pos_of_pos ht₀ _)).2
  rw [mul_comm, ← expect_scale, ← expect_sample_power]
  apply expect_mono hp₀ hp₁
  intro seed
  split_ifs with h
  · rw [mul_one, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le ht h
  · simp [pow_nonneg ht₀.le]

end QuasiKernelBounds.BernoulliSample
