import QuasiKernelBounds.SamplerBins

set_option autoImplicit false

namespace QuasiKernelBounds

open FiniteLaw

/-- A fair binary tag for each class and for each label. -/
abbrev ClassLabelTags (c k : ℕ) := (Fin c → Bool) × (Fin k → Bool)

noncomputable def classLabelTagLaw (c k : ℕ) : FiniteLaw (ClassLabelTags c k) :=
  tensor (product fun _ : Fin c => uniform) (product fun _ : Fin k => uniform)

/-- Heavy vertices use the true tags and light vertices use the false tags. -/
noncomputable def tagMatch {n c k : ℕ} (classOf : Fin n → Fin c) (label : Fin n → Fin k)
    (high : Fin n → Prop) (τ : ClassLabelTags c k) (x : Fin n) : Prop := by
  classical
  exact τ.1 (classOf x) = (if high x then true else false) ∧
    τ.2 (label x) = (if high x then true else false)

theorem prob_tagMatch {n c k : ℕ} (classOf : Fin n → Fin c) (label : Fin n → Fin k)
    (high : Fin n → Prop) (x : Fin n) :
    (classLabelTagLaw c k).prob (fun τ => tagMatch classOf label high τ x) = 1/4 := by
  classical
  let v : Bool := if high x then true else false
  let row := product fun _ : Fin c => (uniform : FiniteLaw Bool)
  let col := product fun _ : Fin k => (uniform : FiniteLaw Bool)
  let a (f : Fin c → Bool) := f (classOf x) = v
  let b (f : Fin k → Bool) := f (label x) = v
  calc
    _ = row.prob a * col.prob b := prob_tensor_and row col a b
    _ = _ := by
      have hunif : (uniform : FiniteLaw Bool).prob (· = v) = 1/2 := by
        rw [prob_uniform_eq]
        norm_num
      have hrow : row.prob a = 1/2 :=
        (prob_product_one (fun _ : Fin c => uniform) (classOf x) (· = v)).trans hunif
      have hcol : col.prob b = 1/2 :=
        (prob_product_one (fun _ : Fin k => uniform) (label x) (· = v)).trans hunif
      rw [hrow,hcol]
      norm_num

theorem prob_tagMatch_pair {n c k : ℕ} (classOf : Fin n → Fin c) (label : Fin n → Fin k)
    (high : Fin n → Prop) (x y : Fin n) (hc : classOf x ≠ classOf y)
    (hl : label x ≠ label y) :
    (classLabelTagLaw c k).prob
      (fun τ => tagMatch classOf label high τ x ∧ tagMatch classOf label high τ y) = 1/16 := by
  classical
  let tx : Bool := if high x then true else false
  let ty : Bool := if high y then true else false
  have heq : (fun τ : ClassLabelTags c k =>
        tagMatch classOf label high τ x ∧ tagMatch classOf label high τ y) =
      (fun τ => (τ.1 (classOf x) = tx ∧ τ.1 (classOf y) = ty) ∧
        (τ.2 (label x) = tx ∧ τ.2 (label y) = ty)) := by
    funext τ
    apply propext
    change (_ ∧ _) ∧ (_ ∧ _) ↔ (_ ∧ _) ∧ (_ ∧ _)
    tauto
  rw [heq]
  let row := product fun _ : Fin c => (uniform : FiniteLaw Bool)
  let col := product fun _ : Fin k => (uniform : FiniteLaw Bool)
  let a (f : Fin c → Bool) := f (classOf x) = tx ∧ f (classOf y) = ty
  let b (f : Fin k → Bool) := f (label x) = tx ∧ f (label y) = ty
  calc
    _ = row.prob a * col.prob b := prob_tensor_and row col a b
    _ = _ := by
      have hunif (v : Bool) : (uniform : FiniteLaw Bool).prob (· = v) = 1/2 := by
        rw [prob_uniform_eq]
        norm_num
      have hrow : row.prob a = 1/2 * (1/2) := by
        exact (prob_product_two (fun _ : Fin c => uniform) hc (· = tx) (· = ty)).trans
          (congrArg₂ (· * ·) (hunif tx) (hunif ty))
      have hcol : col.prob b = 1/2 * (1/2) := by
        exact (prob_product_two (fun _ : Fin k => uniform) hl (· = tx) (· = ty)).trans
          (congrArg₂ (· * ·) (hunif tx) (hunif ty))
      rw [hrow,hcol]
      norm_num

/-- Choose at most one heavy label independently in each class. -/
structure HeavyProcess (n c k : ℕ) where
  classOf : Fin n → Fin c
  label : Fin n → Fin k
  eps : ℝ
  D : ℕ
  eps_nonneg : 0 ≤ eps
  D_pos : 0 < D
  class_bound : ∀ i : Fin c, (Finset.univ.filter fun x => classOf x = i).card ≤ D

namespace HeavyProcess

variable {n c k : ℕ} (P : HeavyProcess n c k)

noncomputable def fiber (i : Fin c) (l : Fin k) : Finset (Fin n) :=
  Finset.univ.filter (fun x => P.classOf x = i ∧ P.label x = l)

def high (x : Fin n) : Prop :=
  P.eps * (P.D : ℝ) ≤ ((P.fiber (P.classOf x) (P.label x)).card : ℝ)

private noncomputable def heavyLabels (i : Fin c) : Finset (Fin k) := by
  classical
  exact Finset.univ.filter (fun l => P.eps * (P.D : ℝ) ≤ ((P.fiber i l).card : ℝ))

private theorem mem_heavyLabels (i : Fin c) (l : Fin k) :
    l ∈ P.heavyLabels i ↔ P.eps * (P.D : ℝ) ≤ ((P.fiber i l).card : ℝ) := by
  classical
  simp [heavyLabels]

private theorem heavy_weight_le (i : Fin c) :
    ((P.heavyLabels i).card : ℝ) * P.eps ≤ 1 := by
  classical
  let Z := Finset.univ.filter (fun x => P.classOf x = i)
  have hf (l : Fin k) : Z.filter (fun x => P.label x = l) = P.fiber i l := by
    ext x
    simp [Z, fiber]
  have hnat : ∑ l ∈ P.heavyLabels i, (P.fiber i l).card ≤ P.D := by
    simp_rw [← hf]
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    exact (Finset.card_filter_le _ _).trans (P.class_bound i)
  have hsum : ∑ l ∈ P.heavyLabels i, ((P.fiber i l).card : ℝ) ≤ (P.D : ℝ) := by
    exact_mod_cast hnat
  have hD : 0 < (P.D : ℝ) := by exact_mod_cast P.D_pos
  have hmul :
      ((P.heavyLabels i).card : ℝ) * P.eps * (P.D : ℝ) ≤ (P.D : ℝ) := by
    calc
      _ = ∑ _ ∈ P.heavyLabels i, P.eps * (P.D : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ _ := (Finset.sum_le_sum fun l hl => (P.mem_heavyLabels i l).mp hl).trans hsum
  apply (mul_le_mul_iff_of_pos_right hD).mp
  simpa only [one_mul] using hmul

noncomputable def law (_τ : ClassLabelTags c k) : FiniteLaw (Fin c → Option (Fin k)) :=
  product fun i => chooseOption (P.heavyLabels i) P.eps P.eps_nonneg (P.heavy_weight_le i)

def selected (τ : ClassLabelTags c k) (ω : Fin c → Option (Fin k)) (x : Fin n) : Prop :=
  P.high x ∧ tagMatch P.classOf P.label P.high τ x ∧ ω (P.classOf x) = some (P.label x)

theorem selected_tagMatch {τ : ClassLabelTags c k} {ω : Fin c → Option (Fin k)}
    {x : Fin n} (hx : P.selected τ ω x) : tagMatch P.classOf P.label P.high τ x := hx.2.1

theorem selected_high {τ : ClassLabelTags c k} {ω : Fin c → Option (Fin k)}
    {x : Fin n} (hx : P.selected τ ω x) : P.high x := hx.1

theorem selected_same_label {τ : ClassLabelTags c k} {ω : Fin c → Option (Fin k)}
    {x y : Fin n} (hx : P.selected τ ω x) (hy : P.selected τ ω y)
    (hxy : P.classOf x = P.classOf y) : P.label x = P.label y := by
  apply Option.some.inj
  rw [← hx.2.2, ← hy.2.2, hxy]

private def selectedAt (τ : ClassLabelTags c k) (x : Fin n) (l : Option (Fin k)) : Prop :=
  P.high x ∧ tagMatch P.classOf P.label P.high τ x ∧ l = some (P.label x)

open scoped Classical in
theorem prob_selected (τ : ClassLabelTags c k) (x : Fin n) :
    (P.law τ).prob (fun ω => P.selected τ ω x) =
      if P.high x ∧ tagMatch P.classOf P.label P.high τ x then P.eps else 0 := by
  classical
  unfold law
  rw [show (fun ω : Fin c → Option (Fin k) => P.selected τ ω x) =
      (fun ω => P.selectedAt τ x (ω (P.classOf x))) from rfl, prob_product_one]
  by_cases hx : P.high x ∧ tagMatch P.classOf P.label P.high τ x
  · rw [if_pos hx]
    have hf : P.selectedAt τ x = fun l => l = some (P.label x) := by
      funext l
      apply propext
      simp [selectedAt,hx.1,hx.2]
    rw [hf]
    rw [prob_chooseOption_some, if_pos ((P.mem_heavyLabels _ _).mpr hx.1)]
  · rw [if_neg hx]
    have hf : P.selectedAt τ x = fun _ => False := by
      funext l
      apply propext
      exact ⟨fun h => hx ⟨h.1,h.2.1⟩,False.elim⟩
    rw [hf, prob_false]

theorem prob_selected_pair (τ : ClassLabelTags c k) {x y : Fin n}
    (hxy : P.classOf x ≠ P.classOf y) :
    (P.law τ).prob (fun ω => P.selected τ ω x ∧ P.selected τ ω y) =
      (P.law τ).prob (fun ω => P.selected τ ω x) *
        (P.law τ).prob (fun ω => P.selected τ ω y) := by
  let row := fun i => chooseOption (P.heavyLabels i) P.eps P.eps_nonneg (P.heavy_weight_le i)
  change (product row).prob (fun ω =>
      P.selectedAt τ x (ω (P.classOf x)) ∧ P.selectedAt τ y (ω (P.classOf y))) =
    (product row).prob (fun ω => P.selectedAt τ x (ω (P.classOf x))) *
      (product row).prob (fun ω => P.selectedAt τ y (ω (P.classOf y)))
  exact (prob_product_two row hxy (P.selectedAt τ x) (P.selectedAt τ y)).trans
    (congrArg₂ (· * ·) (prob_product_one row (P.classOf x) (P.selectedAt τ x)).symm
      (prob_product_one row (P.classOf y) (P.selectedAt τ y)).symm)

end HeavyProcess
end QuasiKernelBounds
