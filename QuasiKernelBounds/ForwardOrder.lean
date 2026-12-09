import Definitions.Def_QuasiKernelBoundsForward
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

set_option autoImplicit false

open scoped BigOperators

namespace QuasiKernelBounds

universe u v

/-- Arithmetic mean over all elements of a finite type. -/
noncomputable def flatMean {Ω : Type u} [Fintype Ω] (f : Ω → ℝ) : ℝ :=
  (∑ x, f x) / (Fintype.card Ω : ℝ)

lemma flatMean_mono {Ω : Type u} [Fintype Ω] {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) :
    flatMean f ≤ flatMean g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

lemma flatMean_const {Ω : Type u} [Fintype Ω] [Nonempty Ω] (r : ℝ) :
    flatMean (fun _ : Ω => r) = r := by
  have h : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [flatMean, nsmul_eq_mul, h]

lemma flatMean_equiv {Ω : Type u} {Λ : Type v} [Fintype Ω] [Fintype Λ]
    (e : Ω ≃ Λ) (f : Λ → ℝ) : flatMean (fun x => f (e x)) = flatMean f := by
  unfold flatMean
  rw [Fintype.card_congr e]
  exact congrArg (fun r : ℝ => r / (Fintype.card Λ : ℝ)) (Fintype.sum_equiv e _ _ fun _ => rfl)

lemma flatMean_comm {Ω : Type u} {Λ : Type v} [Fintype Ω] [Fintype Λ] (f : Ω → Λ → ℝ) :
    flatMean (fun x => flatMean (f x)) = flatMean (fun y => flatMean (fun x => f x y)) := by
  simp only [flatMean, ← Finset.sum_div]
  rw [Finset.sum_comm]
  ring

lemma flatMean_mul_left {Ω : Type u} [Fintype Ω] (c : ℝ) (f : Ω → ℝ) :
    flatMean (fun ω => c * f ω) = c * flatMean f := by
  simp only [flatMean, ← Finset.mul_sum, mul_div_assoc]

lemma flatMean_add_const {Ω : Type u} [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ) (r : ℝ) :
    flatMean (fun x => f x + r) = flatMean f + r := by
  have hh : flatMean (fun _ : Ω => r) = r := flatMean_const r
  simpa only [flatMean, Finset.sum_add_distrib, add_div] using
    congrArg (fun t : ℝ => flatMean f + t) hh

lemma perm_ext_of_compare {j : ℕ} (π ρ : Equiv.Perm (Fin j))
    (h : ∀ x y, π x < π y ↔ ρ x < ρ y) : π = ρ := by
  have hcard : (Finset.univ : Finset (Fin j)).card = j := by simp
  have hmono : StrictMono (fun x => ρ (π.symm x)) := by
    intro x y hxy
    exact (h (π.symm x) (π.symm y)).mp (by simpa using hxy)
  have h₁ := Finset.orderEmbOfFin_unique hcard
    (f := fun x => ρ (π.symm x)) (fun _ => Finset.mem_univ _) hmono
  have h₂ := Finset.orderEmbOfFin_unique hcard
    (f := fun x : Fin j => x) (fun _ => Finset.mem_univ _) strictMono_id
  ext x
  have hx := congrFun (h₁.trans h₂.symm) (π x)
  simpa using congrArg Fin.val hx.symm

/-- Replace the image of a finite family in a linear order by its consecutive ranks. -/
noncomputable def rankEmbedding {α : Type u} [LinearOrder α] {j : ℕ}
    (e : Fin j ↪ α) : Equiv.Perm (Fin j) := by
  let s := Finset.univ.map e
  have hs : s.card = j := by simp [s]
  let p : Fin j → s := fun x => ⟨e x, Finset.mem_map.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩
  have hp : Function.Bijective p := by
    constructor
    · intro x y h
      exact e.injective (congrArg Subtype.val h)
    · intro y
      obtain ⟨x, _, he⟩ := Finset.mem_map.mp y.property
      exact ⟨x, Subtype.ext he⟩
  exact (Equiv.ofBijective p hp).trans (s.orderIsoOfFin hs).symm.toEquiv

lemma rankEmbedding_lt_iff {α : Type u} [LinearOrder α] {j : ℕ}
    (e : Fin j ↪ α) (x y : Fin j) : rankEmbedding e x < rankEmbedding e y ↔ e x < e y := by
  let s := Finset.univ.map e
  have hs : s.card = j := by simp [s]
  let x' : s := ⟨e x, Finset.mem_map.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩
  let y' : s := ⟨e y, Finset.mem_map.mpr ⟨y, Finset.mem_univ _, rfl⟩⟩
  change (s.orderIsoOfFin hs).symm x' < (s.orderIsoOfFin hs).symm y' ↔ x' < y'
  exact (s.orderIsoOfFin hs).symm.lt_iff_lt

/-- Restrict an order of all labels to the labels in the image of an embedding. -/
noncomputable def restrictOrder {j k : ℕ} (e : Fin j ↪ Fin k) (π : Equiv.Perm (Fin k)) :
    Equiv.Perm (Fin j) :=
  rankEmbedding (e.trans π.toEmbedding)

lemma restrictOrder_lt_iff {j k : ℕ} (e : Fin j ↪ Fin k) (π : Equiv.Perm (Fin k))
    (x y : Fin j) : restrictOrder e π x < restrictOrder e π y ↔ π (e x) < π (e y) :=
  rankEmbedding_lt_iff _ _ _

private noncomputable def extendOrderPerm {j k : ℕ} (e : Fin j ↪ Fin k)
    (ρ : Equiv.Perm (Fin j)) : Equiv.Perm (Fin k) := by
  classical
  exact ρ.extendDomain (Equiv.ofInjective e e.injective)

private lemma extendOrderPerm_apply {j k : ℕ} (e : Fin j ↪ Fin k)
    (ρ : Equiv.Perm (Fin j)) (x : Fin j) : extendOrderPerm e ρ (e x) = e (ρ x) := by
  classical
  exact Equiv.Perm.extendDomain_apply_image ρ (Equiv.ofInjective e e.injective) x

private lemma restrictOrder_trans {j k : ℕ} (e : Fin j ↪ Fin k)
    (ρ : Equiv.Perm (Fin j)) (π : Equiv.Perm (Fin k)) :
    restrictOrder e ((extendOrderPerm e ρ).trans π) = ρ.trans (restrictOrder e π) := by
  apply perm_ext_of_compare
  intro x y
  simp only [restrictOrder_lt_iff, Equiv.trans_apply, extendOrderPerm_apply]

private def leftTrans {α : Type u} (p : Equiv.Perm α) : Equiv.Perm (Equiv.Perm α) where
  toFun q := p.trans q
  invFun q := p.symm.trans q
  left_inv q := by ext x; simp
  right_inv q := by ext x; simp

private def rightTrans {α : Type u} (p : Equiv.Perm α) : Equiv.Perm (Equiv.Perm α) where
  toFun q := q.trans p
  invFun q := q.trans p.symm
  left_inv q := by ext x; simp
  right_inv q := by ext x; simp

/-- The relative order on any subset of labels is uniform. -/
lemma flatMean_restrictOrder {j k : ℕ} (e : Fin j ↪ Fin k)
    (f : Equiv.Perm (Fin j) → ℝ) :
    flatMean (fun π => f (restrictOrder e π)) = flatMean f := by
  have hρ (ρ : Equiv.Perm (Fin j)) :
      flatMean (fun π => f (ρ.trans (restrictOrder e π))) =
        flatMean (fun π => f (restrictOrder e π)) := by
    simpa only [leftTrans, Equiv.coe_fn_mk, restrictOrder_trans] using
      flatMean_equiv (leftTrans (extendOrderPerm e ρ)) (fun π => f (restrictOrder e π))
  have hπ (π : Equiv.Perm (Fin k)) :
      flatMean (fun ρ : Equiv.Perm (Fin j) => f (ρ.trans (restrictOrder e π))) = flatMean f :=
    flatMean_equiv (rightTrans (restrictOrder e π)) f
  calc
    _ = flatMean (fun ρ : Equiv.Perm (Fin j) => flatMean (fun π => f (ρ.trans (restrictOrder e π)))) := by
      simp_rw [hρ, flatMean_const]
    _ = flatMean (fun π => flatMean (fun ρ : Equiv.Perm (Fin j) => f (ρ.trans (restrictOrder e π)))) :=
      flatMean_comm _
    _ = _ := by simp_rw [hπ, flatMean_const]

end QuasiKernelBounds
