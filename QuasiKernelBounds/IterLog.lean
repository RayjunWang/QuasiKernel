import Definitions.Def_QuasiKernelBoundsCore
import Mathlib.Tactic
import Mathlib.Order.Filter.AtTopBot.Tendsto

set_option autoImplicit false

namespace QuasiKernelBounds

open Filter

theorem powTower_pos (k : ℕ) : 0 < powTower k := by
  cases k with
  | zero => decide
  | succ k => exact pow_pos (by decide : 0 < (2 : ℕ)) _

theorem powTower_strictMono : StrictMono powTower := by
  apply strictMono_nat_of_lt_succ
  intro k
  exact Nat.lt_two_pow_self

theorem powTower_ge_index (k : ℕ) : k + 1 ≤ powTower k := by
  induction k with
  | zero => decide
  | succ k ih =>
    exact (Nat.succ_le_succ ih).trans (Nat.succ_le_of_lt (powTower_strictMono (Nat.lt_succ_self k)))

/-- The tower thresholds are exact, including at their endpoints. -/
theorem iterLogFactor_threshold (x : ℝ) (k : ℕ) :
    iterLogFactor x ≤ k + 1 ↔ x ≤ (powTower k : ℝ) := by
  unfold iterLogFactor
  rw [Nat.add_comm 1, Nat.add_le_add_iff_right, Nat.find_le_iff]
  constructor
  · rintro ⟨j,hj,h⟩
    have he : max 1 x ≤ (powTower j : ℝ) := Nat.ceil_le.mp h
    exact (le_max_right (1 : ℝ) x).trans (he.trans (by
      exact_mod_cast powTower_strictMono.monotone hj))
  · intro hx
    refine ⟨k,le_rfl,Nat.ceil_le.mpr (max_le ?_ hx)⟩
    exact_mod_cast powTower_pos k

theorem iterLogFactor_pos (x : ℝ) : 0 < iterLogFactor x := by
  unfold iterLogFactor
  omega

theorem iterLogFactor_le_of_le_tower {x : ℝ} {k : ℕ} (h : x ≤ (powTower k : ℝ)) :
    iterLogFactor x ≤ k + 1 := (iterLogFactor_threshold _ _).mpr h

theorem le_tower_of_iterLogFactor_le {x : ℝ} {k : ℕ} (h : iterLogFactor x ≤ k + 1) :
    x ≤ (powTower k : ℝ) := (iterLogFactor_threshold _ _).mp h

theorem iterLogFactor_mono : Monotone iterLogFactor := by
  intro x y hxy
  let k := iterLogFactor y - 1
  have hk : k + 1 = iterLogFactor y := by have hy := iterLogFactor_pos y; dsimp [k]; omega
  rw [← hk]
  exact iterLogFactor_le_of_le_tower (hxy.trans (le_tower_of_iterLogFactor_le (le_of_eq hk.symm)))

theorem iterLogFactor_le_ceil_succ (x : ℝ) : iterLogFactor x ≤ ⌈x⌉₊ + 1 :=
  iterLogFactor_le_of_le_tower ((Nat.le_ceil x).trans (by
    exact_mod_cast (Nat.le_succ ⌈x⌉₊).trans (powTower_ge_index _)))

theorem iterLogFactor_tendsto_atTop : Tendsto iterLogFactor atTop atTop := by
  refine tendsto_atTop.mpr fun n => ?_
  filter_upwards [eventually_ge_atTop ((powTower n : ℝ) + 1)] with x hx
  by_contra! hn
  have ht := le_tower_of_iterLogFactor_le (k := n) (by omega : iterLogFactor x ≤ n + 1)
  linarith

private theorem sq_le_two_pow_of_four_le (m : ℕ) (hm : 4 ≤ m) : m ^ 2 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [pow_succ (2 : ℕ) m]
    have hmInt : (4 : ℤ) ≤ m := by exact_mod_cast hm
    have hm' : ((m + 1)^2 : ℕ) ≤ 2 * m^2 := by
      exact_mod_cast (show ((m : ℤ) + 1)^2 ≤ 2*(m : ℤ)^2 by
        nlinarith [sq_nonneg ((m : ℤ)-4)])
    exact hm'.trans (by omega)

theorem powTower_sq_le_next (k : ℕ) : powTower k ^ 2 ≤ powTower (k + 1) := by
  rcases k with _ | (_ | k)
  · decide
  · decide
  · have h : 4 ≤ powTower (k + 2) := by
      change powTower 2 ≤ powTower (k+2)
      exact powTower_strictMono.monotone (by omega)
    exact sq_le_two_pow_of_four_le _ h

theorem iterLogFactor_le_succ_of_le_pow {x y : ℝ} (hx : 1 ≤ x) (hy : y ≤ x ^ 2) :
    iterLogFactor y ≤ iterLogFactor x + 1 := by
  let k := iterLogFactor x - 1
  have hpos := iterLogFactor_pos x
  have hk : k + 1 = iterLogFactor x := by dsimp [k]; omega
  have ht := le_tower_of_iterLogFactor_le (le_of_eq hk.symm)
  have hbound : y ≤ (powTower (k+1) : ℝ) :=
    hy.trans ((pow_le_pow_left₀ (zero_le_one.trans hx) ht 2).trans (by
      exact_mod_cast powTower_sq_le_next k))
  simpa only [hk] using iterLogFactor_le_of_le_tower hbound

/-- A fixed scale factor and a square cause at most a fixed number of extra iterations. -/
theorem iterLogFactor_le_add_of_le_smul_sq {a x y : ℝ} (ha : 1 ≤ a) (hx : 1 ≤ x)
    (hy : y ≤ a * x ^ 2) :
    iterLogFactor y ≤ iterLogFactor x + iterLogFactor a + 2 := by
  let b := max a x
  have hb : 1 ≤ b := ha.trans (le_max_left _ _)
  have hb' : 0 ≤ b := zero_le_one.trans hb
  have hx' : 0 ≤ x := zero_le_one.trans hx
  have hbound : y ≤ (b^2)^2 := by
    calc
      y ≤ a * x^2 := hy
      _ ≤ b * b^2 := mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ hx' (le_max_right _ _) 2)
        (sq_nonneg x) hb'
      _ ≤ (b^2)^2 := by
        have h : b*b^2 ≤ b^2*b^2 := mul_le_mul_of_nonneg_right
          (by simpa only [pow_two, one_mul] using mul_le_mul_of_nonneg_right hb hb') (sq_nonneg b)
        simpa only [pow_two] using h
  have h1 := iterLogFactor_le_succ_of_le_pow (x := b^2) (show 1 ≤ b^2 by
    exact one_le_pow₀ hb) hbound
  have h2 := iterLogFactor_le_succ_of_le_pow hb (y := b^2) le_rfl
  have h3 : iterLogFactor b ≤ iterLogFactor x + iterLogFactor a := by
    rcases le_total a x with h | h <;> simp [b, max_eq_right h, max_eq_left h]
  omega

end QuasiKernelBounds
