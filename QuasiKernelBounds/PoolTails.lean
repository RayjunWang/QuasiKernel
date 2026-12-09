import QuasiKernelBounds.PoolSampling

set_option autoImplicit false

namespace QuasiKernelBounds.BernoulliSample

open scoped BigOperators

variable {V : Type*} [Fintype V]

omit [Fintype V] in
/-- A binomial estimate for a family of small subsets. -/
theorem card_small_family_le {u : ℝ} (hu₀ : 0 < u) (hu₁ : u ≤ 1)
    (X : Finset V) (F : Finset (Finset V)) (hF : F ⊆ X.powerset)
    (hsize : ∀ Q ∈ F, (Q.card : ℝ) ≤ u * (X.card : ℝ)) :
    (F.card : ℝ) ≤ Real.exp (u * X.card) / Real.rpow u (u * X.card) := by
  classical
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hu₀ _)).2
  calc
    _ = ∑ _Q ∈ F, Real.rpow u (u * (X.card : ℝ)) := by simp
    _ ≤ ∑ Q ∈ F, u ^ Q.card := by
      apply Finset.sum_le_sum
      intro Q hQ
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hu₀ hu₁ (hsize Q hQ)
    _ ≤ ∑ Q ∈ X.powerset, u ^ Q.card := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hF
      intro Q _ _
      exact pow_nonneg hu₀.le _
    _ = (u + 1) ^ X.card := by
      simpa only [Finset.prod_const, Finset.prod_const_one, one_pow, mul_one] using
        (Finset.prod_add (fun _ : V => u) (fun _ => (1 : ℝ)) X).symm
    _ ≤ (Real.exp u) ^ X.card :=
      pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp u) _
    _ = Real.exp (u * X.card) := by rw [Real.exp_mul, Real.rpow_natCast]

/-- The union bound over all small kernels, with their coverage sets as the tests. -/
theorem prob_many_hits_le {a p t : ℝ} (ha : 0 < a) (ha₁ : a ^ 2 ≤ 1)
    (hp : 0 < p) (hp₁ : p ≤ 1) (ht : 1 ≤ t) (hpt : p * t ≤ a)
    (hTail : Real.exp 2 / (a ^ 2 * t ^ (32 : ℕ)) ≤ p / 4)
    (X : Finset V) (F : Finset (Finset V)) (hF : F ⊆ X.powerset)
    (cover : Finset V → Finset V) (hcover : ∀ Q ∈ F, ((cover Q).card : ℝ) ≤ a * X.card)
    (hsize : ∀ Q ∈ F, (Q.card : ℝ) ≤ a ^ 2 * (X.card : ℝ))
    (hs : 1 ≤ a ^ 2 * (X.card : ℝ)) :
    prob p (fun seed => ∃ Q ∈ F,
      32 * (a ^ 2 * (X.card : ℝ)) ≤ ((sample (cover Q) seed).card : ℝ)) ≤ p / 4 := by
  classical
  let u := a ^ 2
  let s := u * (X.card : ℝ)
  have hu : 0 < u := by positivity
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  have hDen : 0 < Real.rpow t (32 * s) := Real.rpow_pos_of_pos ht₀ _
  have hCount : (F.card : ℝ) ≤ Real.exp s / Real.rpow u s :=
    card_small_family_le hu ha₁ X F hF hsize
  have hHit (Q : Finset V) (hQ : Q ∈ F) :
      (1 - p + p * t) ^ (cover Q).card ≤ Real.exp s := by
    have hpt₀ : 0 ≤ p * t := by positivity
    calc
      _ ≤ (Real.exp (p * t)) ^ (cover Q).card := by
        apply pow_le_pow_left₀ (by linarith)
        linarith [Real.add_one_le_exp (p * t)]
      _ = Real.exp ((p * t) * (cover Q).card) := by
        rw [Real.exp_mul (p * t) ((cover Q).card : ℝ), Real.rpow_natCast]
      _ ≤ Real.exp s := by
        apply Real.exp_le_exp.mpr
        calc
          _ ≤ a * (cover Q).card := mul_le_mul_of_nonneg_right hpt (Nat.cast_nonneg _)
          _ ≤ a * (a * X.card) := mul_le_mul_of_nonneg_left (hcover Q hQ) ha.le
          _ = _ := by simp [s,u,pow_two,mul_assoc]
  let BadFor (Q : Finset V) (seed : V → Bool) : Prop :=
    32 * s ≤ ((sample (cover Q) seed).card : ℝ)
  change prob p (fun seed => ∃ Q ∈ F, BadFor Q seed) ≤ p / 4
  calc
    _ ≤ ∑ Q ∈ F, prob p (BadFor Q) := prob_exists_mem_le hp.le hp₁ F BadFor
    _ ≤ ∑ _Q ∈ F, Real.exp s / Real.rpow t (32*s) := by
      apply Finset.sum_le_sum
      intro Q hQ
      exact (prob_large_intersection_le hp.le hp₁ ht (cover Q)).trans
        (div_le_div_of_nonneg_right (hHit Q hQ) hDen.le)
    _ = (F.card : ℝ) * (Real.exp s / Real.rpow t (32*s)) := by simp
    _ ≤ (Real.exp s / Real.rpow u s) * (Real.exp s / Real.rpow t (32*s)) := by
      exact mul_le_mul_of_nonneg_right hCount (by positivity)
    _ = Real.rpow (Real.exp 2 / (u * t ^ (32 : ℕ))) s := by
      change Real.exp s / (u ^ s) * (Real.exp s / t ^ (32*s)) =
        (Real.exp 2 / (u * t ^ (32 : ℕ))) ^ s
      rw [Real.div_rpow (Real.exp_nonneg 2) (by positivity : 0 ≤ u * t ^ (32 : ℕ)),
        Real.mul_rpow hu.le (by positivity : 0 ≤ t ^ (32 : ℕ)),
        ← Real.rpow_natCast t (32 : ℕ), ← Real.rpow_mul ht₀.le,
        ← Real.exp_mul, show (2 : ℝ) * s = s + s by ring, Real.exp_add]
      norm_num
      ring
    _ ≤ Real.rpow (p / 4) s := Real.rpow_le_rpow (by positivity) hTail (by linarith)
    _ ≤ p / 4 := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge (by positivity : 0 < p / 4) (by linarith) hs

end QuasiKernelBounds.BernoulliSample
