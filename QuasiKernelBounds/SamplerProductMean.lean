import QuasiKernelBounds.SamplerProductLaw

set_option autoImplicit false

namespace QuasiKernelBounds.FiniteLaw

open scoped BigOperators

variable {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X]

/-- The mean of a product of independent coordinate statistics. -/
theorem mean_product (law : I → FiniteLaw X) (f : I → X → ℝ) :
    (product law).mean (fun x => ∏ i : I, f i (x i)) = ∏ i : I, (law i).mean (f i) := by
  simp_rw [mean, Fintype.prod_sum, product]
  apply Finset.sum_congr rfl
  intro x _
  exact (Finset.prod_mul_distrib).symm

theorem mean_product_one (law : I → FiniteLaw X) (i : I) (f : X → ℝ) :
    (product law).mean (fun x => f (x i)) = (law i).mean f := by
  let e (j : I) (x : X) : ℝ := if j = i then f x else 1
  have h (x : I → X) : f (x i) = ∏ j : I, e j (x j) := by
    rw [Finset.prod_eq_single i (fun j _ hj => by simp [e, hj]) (by simp)]
    simp [e]
  simp only [funext h, mean_product]
  rw [Finset.prod_eq_single i (fun j _ hj => by simp [e, hj]) (by simp)]
  simp [e]

theorem mean_product_two (law : I → FiniteLaw X) {i j : I} (hij : i ≠ j) (f g : X → ℝ) :
    (product law).mean (fun x => f (x i) * g (x j)) = (law i).mean f * (law j).mean g := by
  let e (r : I) (x : X) : ℝ := if r = i then f x else if r = j then g x else 1
  have hsub : ({i, j} : Finset I) ⊆ Finset.univ := Finset.subset_univ _
  have hrest (r : I) (hr : r ∉ ({i,j} : Finset I)) : r ≠ i ∧ r ≠ j := by simpa using hr
  have h (x : I → X) : f (x i) * g (x j) = ∏ r : I, e r (x r) := by
    rw [← Finset.prod_subset hsub (fun r _ hr => by simp [e, (hrest r hr).1, (hrest r hr).2])]
    simp [e, hij, hij.symm]
  simp only [funext h, mean_product]
  rw [← Finset.prod_subset hsub (fun r _ hr => by simp [e, (hrest r hr).1, (hrest r hr).2])]
  simp [e, hij, hij.symm]

end QuasiKernelBounds.FiniteLaw
