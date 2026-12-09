import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace QuasiKernelBounds

open scoped BigOperators

/-- A probability law on a finite type, represented by its real point masses. -/
structure FiniteLaw (Ω : Type*) [Fintype Ω] where
  mass : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ mass ω
  sum_one : ∑ ω, mass ω = 1

namespace FiniteLaw

variable {Ω Υ : Type*} [Fintype Ω] [Fintype Υ]

/-- The expectation of a real statistic under a finite probability law. -/
def mean (law : FiniteLaw Ω) (f : Ω → ℝ) : ℝ :=
  ∑ ω, law.mass ω * f ω

noncomputable def prob (law : FiniteLaw Ω) (event : Ω → Prop) : ℝ := by
  classical
  exact law.mean fun ω => if event ω then 1 else 0

theorem mean_nonneg (law : FiniteLaw Ω) {f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω) :
    0 ≤ law.mean f :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (law.nonneg ω) (hf ω)

theorem mean_mono (law : FiniteLaw Ω) {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    law.mean f ≤ law.mean g :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (law.nonneg ω)

@[simp] theorem mean_const (law : FiniteLaw Ω) (a : ℝ) : law.mean (fun _ => a) = a := by
  simp [mean, ← Finset.sum_mul, law.sum_one]

theorem mean_add (law : FiniteLaw Ω) (f g : Ω → ℝ) :
    law.mean (fun ω => f ω + g ω) = law.mean f + law.mean g := by
  simp [mean, mul_add, Finset.sum_add_distrib]

theorem mean_mul_left (law : FiniteLaw Ω) (f : Ω → ℝ) (a : ℝ) :
    law.mean (fun ω => a * f ω) = a * law.mean f := by
  simp [mean, Finset.mul_sum, mul_left_comm]

theorem mean_comm (law : FiniteLaw Ω) (other : FiniteLaw Υ) (f : Ω → Υ → ℝ) :
    law.mean (fun x => other.mean (fun y => f x y)) =
      other.mean (fun y => law.mean (fun x => f x y)) := by
  simp only [mean, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  ring

theorem mean_congr (law : FiniteLaw Ω) {f g : Ω → ℝ}
    (h : ∀ ω, 0 < law.mass ω → f ω = g ω) : law.mean f = law.mean g := by
  refine Finset.sum_congr rfl fun ω _ => ?_
  rcases eq_or_lt_of_le (law.nonneg ω) with h0 | h0
  · simp [← h0]
  · rw [h ω h0]

theorem prob_nonneg (law : FiniteLaw Ω) (event : Ω → Prop) : 0 ≤ law.prob event := by
  classical
  apply law.mean_nonneg
  intro ω
  split_ifs <;> norm_num

theorem prob_le_one (law : FiniteLaw Ω) (event : Ω → Prop) : law.prob event ≤ 1 := by
  classical
  rw [← law.mean_const 1]
  apply law.mean_mono
  intro ω
  split_ifs <;> norm_num

theorem prob_mono (law : FiniteLaw Ω) {p q : Ω → Prop} (h : ∀ ω, p ω → q ω) :
    law.prob p ≤ law.prob q := by
  classical
  apply law.mean_mono
  intro ω
  by_cases hp : p ω
  · simp [hp, h ω hp]
  · by_cases hq : q ω <;> simp [hp, hq]

theorem prob_congr (law : FiniteLaw Ω) {p q : Ω → Prop}
    (h : ∀ ω, 0 < law.mass ω → (p ω ↔ q ω)) : law.prob p = law.prob q := by
  classical
  apply law.mean_congr
  intro ω hω
  simp [h ω hω]

theorem prob_or_le (law : FiniteLaw Ω) (p q : Ω → Prop) :
    law.prob (fun ω => p ω ∨ q ω) ≤ law.prob p + law.prob q := by
  classical
  rw [prob, prob, prob, ← law.mean_add]
  apply law.mean_mono
  intro ω
  by_cases hp : p ω <;> by_cases hq : q ω <;> simp [hp, hq]

noncomputable def uniform [Nonempty Ω] : FiniteLaw Ω where
  mass := fun _ => 1 / Fintype.card Ω
  nonneg := fun _ => by positivity
  sum_one := by
    have h : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [nsmul_eq_mul, h]

theorem uniform_mean [Nonempty Ω] (f : Ω → ℝ) :
    (uniform : FiniteLaw Ω).mean f = (∑ ω, f ω) / Fintype.card Ω := by
  simp_rw [mean, uniform, one_div, ← Finset.mul_sum, div_eq_inv_mul]

/-- Draw the second component according to a law depending on the first draw. -/
def join {X : Ω → Type*} [∀ ω, Fintype (X ω)]
    (law : FiniteLaw Ω) (next : ∀ ω, FiniteLaw (X ω)) : FiniteLaw (Σ ω, X ω) where
  mass := fun x => law.mass x.1 * (next x.1).mass x.2
  nonneg := fun x => mul_nonneg (law.nonneg x.1) ((next x.1).nonneg x.2)
  sum_one := by
    rw [Fintype.sum_sigma]
    simp_rw [← Finset.mul_sum, (next _).sum_one, mul_one]
    exact law.sum_one

theorem mean_join {X : Ω → Type*} [∀ ω, Fintype (X ω)]
    (law : FiniteLaw Ω) (next : ∀ ω, FiniteLaw (X ω)) (f : (Σ ω, X ω) → ℝ) :
    (law.join next).mean f = law.mean (fun ω => (next ω).mean (fun x => f ⟨ω, x⟩)) := by
  rw [mean, Fintype.sum_sigma]
  simp_rw [join, mul_assoc, ← Finset.mul_sum]
  rfl

/-- Transport a law along a finite-valued function. -/
noncomputable def map (law : FiniteLaw Ω) (f : Ω → Υ) : FiniteLaw Υ := by
  classical
  refine ⟨fun y => law.prob (fun x => f x = y), fun y => law.prob_nonneg _, ?_⟩
  simp_rw [prob, mean]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have h (x : Ω) : (∑ y : Υ, if f x = y then (1 : ℝ) else 0) = 1 := by
    simp [eq_comm]
  simp_rw [h, mul_one]
  exact law.sum_one

theorem mean_map (law : FiniteLaw Ω) (f : Ω → Υ) (v : Υ → ℝ) :
    (law.map f).mean v = law.mean (fun x => v (f x)) := by
  classical
  simp_rw [mean, map, prob, mean, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp_rw [mul_assoc, ← Finset.mul_sum]
  congr 1
  simp_rw [ite_mul, one_mul, zero_mul]
  simp [eq_comm]

end FiniteLaw

end QuasiKernelBounds
