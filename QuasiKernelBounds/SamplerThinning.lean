import QuasiKernelBounds.SamplerProductLaw
import Mathlib.Data.Fintype.Powerset

set_option autoImplicit false

namespace QuasiKernelBounds.FiniteLaw

variable {Ω V : Type*} [Fintype Ω] [Fintype V] [DecidableEq V]

/-- Retain a vertex from the original sample if its independent coin is true. -/
def thinned (selected : Ω → Finset V) (ω : (Σ _ : Ω, V → Bool)) : Finset V :=
  (selected ω.1).filter fun x => ω.2 x = true

theorem thinned_subset (selected : Ω → Finset V) (ω : (Σ _ : Ω, V → Bool)) :
    thinned selected ω ⊆ selected ω.1 :=
  Finset.filter_subset _ _

/-- The original outcome paired with an independent thinning draw. -/
def thinning (law : FiniteLaw Ω) (rate : V → ℝ)
    (hn : ∀ v, 0 ≤ rate v) (hu : ∀ v, rate v ≤ 1) :
    FiniteLaw (Σ _ : Ω, V → Bool) :=
  law.join fun _ => product (fun v => coin (rate v) (hn v) (hu v))

theorem prob_thinning_fst (law : FiniteLaw Ω) (rate : V → ℝ)
    (hn : ∀ v, 0 ≤ rate v) (hu : ∀ v, rate v ≤ 1) (event : Ω → Prop) :
    (law.thinning rate hn hu).prob (fun ω => event ω.1) = law.prob event := by
  classical
  unfold thinning
  rw [prob_join]
  simp only [prob]
  apply law.mean_congr
  intro ω _
  exact mean_const (product (fun v : V => coin (rate v) (hn v) (hu v))) (if event ω then 1 else 0)

theorem mean_thinning_fst (law : FiniteLaw Ω) (rate : V → ℝ)
    (hn : ∀ v, 0 ≤ rate v) (hu : ∀ v, rate v ≤ 1) (stat : Ω → ℝ) :
    (law.thinning rate hn hu).mean (fun ω => stat ω.1) = law.mean stat := by
  unfold thinning
  rw [mean_join]
  simp only [mean_const]

theorem prob_thinning_one (law : FiniteLaw Ω) (rate : V → ℝ)
    (hn : ∀ v, 0 ≤ rate v) (hu : ∀ v, rate v ≤ 1)
    (selected : Ω → Finset V) (x : V) (event : Ω → Prop) :
    (law.thinning rate hn hu).prob (fun ω => event ω.1 ∧ x ∈ thinned selected ω) =
      rate x * law.prob (fun ω => event ω ∧ x ∈ selected ω) := by
  classical
  unfold thinning
  rw [prob_join, prob, ← law.mean_mul_left]
  apply law.mean_congr
  intro ω _
  by_cases h : event ω ∧ x ∈ selected ω
  · have he : (fun b : V → Bool => event ω ∧ x ∈ thinned selected ⟨ω, b⟩) =
          (fun b : V → Bool => b x = true) := by
      funext b
      simp [thinned, h.1, h.2]
    rw [he, prob_product_one (fun v => coin (rate v) (hn v) (hu v)) x
      (fun b => b = true), prob_coin_true]
    simp [h]
  · have he : (fun b : V → Bool => event ω ∧ x ∈ thinned selected ⟨ω, b⟩) =
          (fun _ => False) := by
      funext b
      exact propext ⟨fun p => h ⟨p.1, thinned_subset _ _ p.2⟩, False.elim⟩
    rw [he, prob_false]
    simp [h]

theorem prob_thinning_two (law : FiniteLaw Ω) (rate : V → ℝ)
    (hn : ∀ v, 0 ≤ rate v) (hu : ∀ v, rate v ≤ 1)
    (selected : Ω → Finset V) {x y : V} (hxy : x ≠ y) (event : Ω → Prop) :
    (law.thinning rate hn hu).prob (fun ω => event ω.1 ∧ x ∈ thinned selected ω ∧ y ∈ thinned selected ω) =
      rate x * rate y * law.prob (fun ω => event ω ∧ x ∈ selected ω ∧ y ∈ selected ω) := by
  classical
  unfold thinning
  rw [prob_join, prob, ← law.mean_mul_left]
  apply law.mean_congr
  intro ω _
  by_cases h : event ω ∧ x ∈ selected ω ∧ y ∈ selected ω
  · have he : (fun b : V → Bool => event ω ∧ x ∈ thinned selected ⟨ω, b⟩ ∧
          y ∈ thinned selected ⟨ω, b⟩) =
          (fun b : V → Bool => b x = true ∧ b y = true) := by
      funext b
      simp [thinned, h.1, h.2.1, h.2.2]
    rw [he, prob_product_two (fun v => coin (rate v) (hn v) (hu v)) hxy
      (fun b => b = true) (fun b => b = true), prob_coin_true, prob_coin_true]
    simp [h]
  · have he : (fun b : V → Bool => event ω ∧ x ∈ thinned selected ⟨ω, b⟩ ∧
          y ∈ thinned selected ⟨ω, b⟩) = (fun _ => False) := by
      funext b
      exact propext ⟨fun p => h ⟨p.1, thinned_subset _ _ p.2.1, thinned_subset _ _ p.2.2⟩,
        False.elim⟩
    rw [he, prob_false]
    simp [h]

/-- Every event containing a positive-mass outcome has positive probability. -/
theorem mass_le_prob_of_mem (law : FiniteLaw Ω) (event : Ω → Prop)
    (ω : Ω) (hω : event ω) : law.mass ω ≤ law.prob event := by
  classical
  have h := Finset.single_le_sum (s := (Finset.univ : Finset Ω))
    (f := fun x => law.mass x * (if event x then (1 : ℝ) else 0))
    (fun i _ => mul_nonneg (law.nonneg i) (by split_ifs <;> norm_num)) (Finset.mem_univ ω)
  simpa only [hω, if_true, mul_one, prob, mean] using h

/-- Divide the desired marginal by a raw marginal, with the zero case
consistent with real division. -/
theorem ratio_mul_eq_of_le {q p : ℝ} (hq : 0 ≤ q) (hqp : q ≤ p) :
    0 ≤ q / p ∧ q / p ≤ 1 ∧ q / p * p = q := by
  by_cases h : p = 0
  · subst p
    have h' : q = 0 := le_antisymm hqp hq
    simp [h']
  · have hp : 0 < p := lt_of_le_of_ne (hq.trans hqp) (Ne.symm h)
    exact ⟨div_nonneg hq hp.le, (div_le_one hp).mpr hqp, div_mul_cancel₀ _ h⟩

end QuasiKernelBounds.FiniteLaw


