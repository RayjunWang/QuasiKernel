import QuasiKernelBounds.SamplerProductLaw
import Mathlib.Data.Fintype.Option

set_option autoImplicit false

namespace QuasiKernelBounds.FiniteLaw

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem prob_eq_mass (law : FiniteLaw V) (v : V) :
    law.prob (fun x => x = v) = law.mass v := by
  classical
  rw [prob, mean, Finset.sum_eq_single v]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

/-- Choose an element of a finite set with the specified common point mass,
spending the remaining mass on no choice. -/
def chooseOption (S : Finset V) (w : ℝ) (hw : 0 ≤ w) (hS : (S.card : ℝ) * w ≤ 1) :
    FiniteLaw (Option V) where
  mass := fun x => match x with
    | none => 1 - (S.card : ℝ) * w
    | some v => if v ∈ S then w else 0
  nonneg := fun x => by
    cases x with
    | none => exact sub_nonneg.mpr hS
    | some v =>
      change 0 ≤ if v ∈ S then w else 0
      split_ifs <;> simp [hw]
  sum_one := by
    rw [Fintype.sum_option]
    change 1 - (S.card : ℝ) * w + (∑ v : V, if v ∈ S then w else 0) = 1
    rw [← Finset.sum_filter]
    have hfilter : Finset.univ.filter (fun v : V => v ∈ S) = S := by
      ext v
      simp
    rw [hfilter]
    simp [nsmul_eq_mul]

theorem prob_chooseOption_some (S : Finset V) (w : ℝ) (hw : 0 ≤ w)
    (hS : (S.card : ℝ) * w ≤ 1) (v : V) :
    (chooseOption S w hw hS).prob (fun x => x = some v) = if v ∈ S then w else 0 := by
  rw [prob_eq_mass]
  rfl

theorem prob_uniform_eq_left [Nonempty V] (a : V) :
    (uniform : FiniteLaw V).prob (fun x => a = x) = 1 / Fintype.card V := by
  rw [show (fun x : V => a = x) = (fun x => x = a) from
    funext fun x => propext eq_comm, prob_uniform_eq]

/-- The probability of agreement of two independent fair coordinates. -/
theorem prob_product_uniform_eq {I U : Type*} [Fintype I] [DecidableEq I]
    [Fintype U] [DecidableEq U] [Nonempty U] {i j : I} (hij : i ≠ j) :
    (product (fun _ : I => (uniform : FiniteLaw U))).prob (fun x => x i = x j) =
      1 / Fintype.card U := by
  classical
  let law := product (fun _ : I => (uniform : FiniteLaw U))
  have hfun (x : I → U) : (if x i = x j then (1 : ℝ) else 0) =
      ∑ a : U, if x i = a ∧ x j = a then (1 : ℝ) else 0 := by
    rw [Finset.sum_eq_single (x i)]
    · by_cases he : x i = x j <;> simp [he, eq_comm]
    · intro b _ hb
      simp [ne_comm.mp hb]
    · simp
  calc
    law.prob (fun x => x i = x j) = ∑ a : U, law.prob (fun x => x i = a ∧ x j = a) := by
      simp only [prob]
      calc
        _ = law.mean (fun x => ∑ a : U, if x i = a ∧ x j = a then (1 : ℝ) else 0) := by
          apply mean_congr
          intro x _
          by_cases hx : x i = x j <;> simpa only [hx, if_true, if_false] using hfun x
        _ = _ := by
          rw [mean_finset_sum]
          apply Finset.sum_congr rfl
          intro a _
          apply mean_congr
          intro x _
          by_cases hx : x i = a ∧ x j = a <;> simp [hx]
    _ = ∑ _ : U, (1 / Fintype.card U : ℝ) * (1 / Fintype.card U) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [prob_product_two _ hij (fun b => b = a) (fun b => b = a), prob_uniform_eq]
    _ = _ := by simp [div_eq_mul_inv]

end QuasiKernelBounds.FiniteLaw

namespace QuasiKernelBounds

open FiniteLaw

/-- Independent bins of the classes and of the distinct labels. -/
abbrev ClassLabelBins (c k t : ℕ) := (Fin c → Fin t) × (Fin k → Fin t)

noncomputable def classLabelBinLaw (c k t : ℕ) (ht : 0 < t) :
    FiniteLaw (ClassLabelBins c k t) := by
  letI : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  exact tensor (product fun _ : Fin c => uniform) (product fun _ : Fin k => uniform)

theorem match_bin_prob {c k t : ℕ} (ht : 0 < t) (i : Fin c) (l : Fin k) :
    (classLabelBinLaw c k t ht).prob (fun x => x.1 i = x.2 l) = 1 / (t : ℝ) := by
  classical
  letI : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  unfold classLabelBinLaw
  rw [prob_tensor, ← mean_const (product (fun _ : Fin c => (uniform : FiniteLaw (Fin t)))) (1 / (t : ℝ))]
  apply mean_congr
  intro x _
  rw [prob_product_one _ l (fun b => x i = b), prob_uniform_eq_left, Fintype.card_fin]

theorem match_two_bins_prob {c k t : ℕ} (ht : 0 < t) (i j : Fin c) {l m : Fin k} (hlm : l ≠ m) :
    (classLabelBinLaw c k t ht).prob (fun x => x.1 i = x.2 l ∧ x.1 j = x.2 m) =
      (1 / (t : ℝ)) ^ 2 := by
  classical
  letI : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  unfold classLabelBinLaw
  rw [prob_tensor]
  calc
    _ = (product (fun _ : Fin c => (uniform : FiniteLaw (Fin t)))).mean
        (fun _ => (1 / (t : ℝ)) ^ 2) := by
      apply mean_congr
      intro x _
      rw [prob_product_two _ hlm (fun b => x i = b) (fun b => x j = b)]
      simp only [prob_uniform_eq_left, Fintype.card_fin, pow_two]
    _ = _ := mean_const _ _

theorem match_two_same_bin_prob {c k t : ℕ} (ht : 0 < t) {i j : Fin c}
    (hij : i ≠ j) {l m : Fin k} (hlm : l ≠ m) :
    (classLabelBinLaw c k t ht).prob
      (fun x => x.1 i = x.2 l ∧ x.1 j = x.2 m ∧ x.1 i = x.1 j) = (1 / (t : ℝ)) ^ 3 := by
  classical
  letI : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  unfold classLabelBinLaw
  rw [prob_tensor]
  let classLaw := product (fun _ : Fin c => (uniform : FiniteLaw (Fin t)))
  calc
    _ = classLaw.mean (fun x => (1 / (t : ℝ)) ^ 2 * (if x i = x j then 1 else 0)) := by
      apply mean_congr
      intro x _
      by_cases he : x i = x j
      · simp only [he, and_true, if_true, mul_one]
        rw [prob_product_two _ hlm (fun b => x j = b) (fun b => x j = b)]
        simp only [prob_uniform_eq_left, Fintype.card_fin, pow_two]
      · simp only [he, and_false, prob_false, if_false, mul_zero]
    _ = _ := by
      rw [mean_mul_left]
      have h : classLaw.prob (fun x => x i = x j) = 1 / (t : ℝ) := by
        rw [prob_product_uniform_eq hij, Fintype.card_fin]
      calc
        _ = (1 / (t : ℝ)) ^ 2 * classLaw.prob (fun x => x i = x j) := by
          congr 1
          simp only [prob]
          apply mean_congr
          intro x _
          by_cases hx : x i = x j <;> simp [hx]
        _ = _ := by rw [h]; ring

end QuasiKernelBounds


