import QuasiKernelBounds.IterLog

set_option autoImplicit false

namespace QuasiKernelBounds

noncomputable abbrev cubeRoot (x : ℝ) : ℝ := x ^ (1 / 3 : ℝ)

theorem cubeRoot_cube {x : ℝ} (hx : 0 ≤ x) : cubeRoot x ^ 3 = x := by
  rw [show cubeRoot x ^ 3 = x ^ ((1 / 3 : ℝ) * (3 : ℕ)) from
    (Real.rpow_mul_natCast hx (1 / 3) 3).symm]
  norm_num

theorem cubeRoot_sq {x : ℝ} (hx : 0 ≤ x) : cubeRoot x ^ 2 = x ^ (2 / 3 : ℝ) := by
  rw [show cubeRoot x ^ 2 = x ^ ((1 / 3 : ℝ) * (2 : ℕ)) from
    (Real.rpow_mul_natCast hx (1 / 3) 2).symm]
  norm_num

theorem cubeRoot_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ cubeRoot x :=
  Real.rpow_nonneg hx _

theorem cubeRoot_pos {x : ℝ} (hx : 0 < x) : 0 < cubeRoot x :=
  Real.rpow_pos_of_pos hx _

theorem cubeRoot_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : cubeRoot x ≤ cubeRoot y :=
  Real.rpow_le_rpow hx hxy (by norm_num)

theorem one_le_cubeRoot {x : ℝ} (hx : 1 ≤ x) : 1 ≤ cubeRoot x :=
  Real.one_le_rpow hx (by norm_num)

theorem logFactor_le_four_sqrt {x : ℝ} (hx : 1 ≤ x) :
    (iterLogFactor x : ℝ) ≤ 4 * Real.sqrt x := by
  have hs : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr hx
  have h₁ := iterLogFactor_le_succ_of_le_pow hs
    (le_of_eq (Real.sq_sqrt (zero_le_one.trans hx)).symm)
  have h₂ := iterLogFactor_le_ceil_succ (Real.sqrt x)
  have h₃ : (iterLogFactor x : ℝ) ≤ (⌈Real.sqrt x⌉₊ : ℝ) + 2 := by
    exact_mod_cast (show iterLogFactor x ≤ ⌈Real.sqrt x⌉₊ + 2 by omega)
  have h₄ := Nat.ceil_lt_add_one (Real.sqrt_nonneg x)
  linarith only [h₃,h₄,hs]

/-- If a deletion covers at least the specified fraction of the eligible set,
the cube-root potential drops by the corresponding logarithmic factor. -/
theorem cubeRoot_drop {c : ℝ} (hc : 0 < c) {h r : ℕ} (hh : 0 < h) (hrh : r ≤ h)
    (hCover : c * ((h : ℝ) ^ (2 / 3 : ℝ)) * cubeRoot (iterLogFactor (h : ℝ) : ℝ) ≤ (r : ℝ)) :
    c * cubeRoot (iterLogFactor (h : ℝ) : ℝ) ≤
      3 * (cubeRoot (h : ℝ) - cubeRoot ((h - r : ℕ) : ℝ)) := by
  let X := cubeRoot (h : ℝ)
  let Y := cubeRoot ((h-r : ℕ) : ℝ)
  have hX : 0 < X := cubeRoot_pos (by exact_mod_cast hh)
  have hY : 0 ≤ Y := cubeRoot_nonneg (Nat.cast_nonneg _)
  have hYX : Y ≤ X := cubeRoot_mono (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le h r)
  have hGap : (r : ℝ) ≤ X^2 * (3 * (X-Y)) := by
    have hb : X^2+X*Y+Y^2 ≤ 3*X^2 := by
      have hm := mul_le_mul_of_nonneg_left hYX hX.le
      have hp := pow_le_pow_left₀ hY hYX 2
      nlinarith only [hm,hp]
    have he := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hYX)
    rw [show (X-Y)*(X^2+X*Y+Y^2)=X^3-Y^3 by ring,
      cubeRoot_cube (Nat.cast_nonneg h), cubeRoot_cube (Nat.cast_nonneg (h-r)),
      Nat.cast_sub hrh] at he
    linarith only [he,show (X-Y)*(3*X^2)=X^2*(3*(X-Y)) by ring]
  apply (mul_le_mul_iff_of_pos_left (sq_pos_of_pos hX)).mp
  calc
    _ = c * ((h : ℝ) ^ (2 / 3 : ℝ)) * cubeRoot (iterLogFactor (h : ℝ) : ℝ) := by
      rw [← cubeRoot_sq (Nat.cast_nonneg h)]
      unfold X
      ring
    _ ≤ r := hCover
    _ ≤ _ := hGap

/-- Potential for a covering family of a graph of order at most N. -/
noncomputable def coverPotential (c : ℝ) (N h : ℕ) : ℝ :=
  (6 / c) * (cubeRoot (h : ℝ) / cubeRoot (iterLogFactor (N : ℝ) : ℝ) +
    min (cubeRoot (h : ℝ)) (cubeRoot (Real.sqrt (N : ℝ))))

theorem coverPotential_nonneg {c : ℝ} (hc : 0 < c) (N h : ℕ) :
    0 ≤ coverPotential c N h := by
  unfold coverPotential
  positivity

theorem coverPotential_mono {c : ℝ} (hc : 0 < c) (N : ℕ) :
    Monotone (coverPotential c N) := by
  intro h k hhk
  unfold coverPotential
  have h : cubeRoot (h : ℝ) ≤ cubeRoot (k : ℝ) :=
    cubeRoot_mono (Nat.cast_nonneg _) (by exact_mod_cast hhk)
  have hden := cubeRoot_nonneg (Nat.cast_nonneg (iterLogFactor (N : ℝ)))
  exact mul_le_mul_of_nonneg_left
    (add_le_add (div_le_div_of_nonneg_right h hden) (min_le_min h le_rfl)) (by positivity)

theorem coverPotential_drop {c : ℝ} (hc : 0 < c) (N : ℕ) {h r : ℕ} (hh : 0 < h)
    (hrh : r ≤ h)
    (hCover : c * ((h : ℝ) ^ (2 / 3 : ℝ)) * cubeRoot (iterLogFactor (h : ℝ) : ℝ) ≤ (r : ℝ)) :
    coverPotential c N (h-r) + 1 ≤ coverPotential c N h := by
  let X := cubeRoot (h : ℝ)
  let Y := cubeRoot ((h-r : ℕ) : ℝ)
  let L := cubeRoot (iterLogFactor (N : ℝ) : ℝ)
  let B := cubeRoot (Real.sqrt (N : ℝ))
  let l := cubeRoot (iterLogFactor (h : ℝ) : ℝ)
  have hL : 0 < L := cubeRoot_pos (by exact_mod_cast iterLogFactor_pos (N : ℝ))
  have hOne : 1 ≤ l := one_le_cubeRoot (by exact_mod_cast iterLogFactor_pos (h : ℝ))
  have hXY : Y ≤ X := cubeRoot_mono (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le h r)
  have hDrop : c*l ≤ 3*(X-Y) := cubeRoot_drop hc hh hrh hCover
  have hc' : 0 < 6/c := by positivity
  change 6/c * (Y/L + min Y B) + 1 ≤ 6/c * (X/L + min X B)
  by_cases hHead : Real.sqrt (N : ℝ) ≤ (h : ℝ)
  · have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg (N : ℝ)) hHead 2
    rw [Real.sq_sqrt (Nat.cast_nonneg N)] at hsq
    have hh' : (1:ℝ) ≤ h := by exact_mod_cast hh
    have hLog := iterLogFactor_le_succ_of_le_pow hh' hsq
    have hLle : L ≤ 2*l := by
      have hLog' : (iterLogFactor (N : ℝ) : ℝ) ≤ 2 * (iterLogFactor (h : ℝ) : ℝ) := by
        exact_mod_cast (show iterLogFactor (N : ℝ) ≤ 2 * iterLogFactor (h : ℝ) by
          have := iterLogFactor_pos (h : ℝ)
          omega)
      have hcub : L ^ 3 ≤ (2*l)^3 := by
        rw [mul_pow,cubeRoot_cube (Nat.cast_nonneg _),cubeRoot_cube (Nat.cast_nonneg _)]
        have h0 := Nat.cast_nonneg (α := ℝ) (iterLogFactor (h : ℝ))
        nlinarith only [hLog',h0]
      exact le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity) hcub
    have hGap : c * L ≤ 6 * (X-Y) := by
      have h := mul_le_mul_of_nonneg_left hLle hc.le
      nlinarith only [hDrop,h,show c*(2*l)=2*(c*l) by ring]
    have hDiv : c / 6 ≤ X/L - Y/L := by
      rw [← sub_div]
      apply (le_div_iff₀ hL).mpr
      linarith only [hGap,show c / 6 * L = c * L / 6 by ring]
    have hSum : c/6 ≤ (X/L + min X B) - (Y/L + min Y B) := by
      linarith only [hDiv,min_le_min hXY (le_refl B)]
    have hScale := mul_le_mul_of_nonneg_left hSum hc'.le
    have hEq : (6/c)*(c/6) = 1 := by field_simp
    rw [hEq,mul_sub] at hScale
    linarith only [hScale]
  · have hXB : X ≤ B := cubeRoot_mono (Nat.cast_nonneg _) (le_of_not_ge hHead)
    rw [min_eq_left hXB,min_eq_left (hXY.trans hXB)]
    have hGap : c / 6 ≤ X-Y := by
      have ho := mul_le_mul_of_nonneg_left hOne hc.le
      linarith only [hDrop,ho,hc]
    have hSum : c/6 ≤ (X/L + X) - (Y/L + Y) := by
      linarith only [hGap,div_le_div_of_nonneg_right hXY hL.le]
    have hScale := mul_le_mul_of_nonneg_left hSum hc'.le
    have hEq : (6/c)*(c/6) = 1 := by field_simp
    rw [hEq,mul_sub] at hScale
    linarith only [hScale]

theorem coverPotential_bound {c : ℝ} (hc : 0 < c) {N h : ℕ} (hN : 1 ≤ N) (hhN : h ≤ N) :
    coverPotential c N h ≤ (18/c) * cubeRoot ((N : ℝ)/(iterLogFactor (N : ℝ) : ℝ)) := by
  let l : ℝ := iterLogFactor (N : ℝ)
  let B := Real.sqrt (N : ℝ)
  have hl : 0 < l := by dsimp [l]; exact_mod_cast iterLogFactor_pos (N : ℝ)
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hX := cubeRoot_mono (Nat.cast_nonneg h) (by exact_mod_cast hhN : (h : ℝ) ≤ N)
  have hL := logFactor_le_four_sqrt hN'
  have hBbound : B ≤ 4*((N : ℝ)/l) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hl).mpr
    have h : l ≤ 4 * B := hL
    have h' := mul_le_mul_of_nonneg_left h hB
    have hSq : B * B = (N : ℝ) := by
      dsimp [B]
      rw [← pow_two, Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [show B*(4*B)=4*(N : ℝ) by rw [← mul_assoc, mul_comm B 4,mul_assoc,hSq]] at h'
    exact h'
  let r := cubeRoot ((N : ℝ)/l)
  have hr : 0 ≤ r := cubeRoot_nonneg (by positivity)
  have hSecond : cubeRoot B ≤ 2*r := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
    rw [mul_pow,cubeRoot_cube hB,cubeRoot_cube (by positivity : 0 ≤ (N:ℝ)/l)]
    have hPos : 0 ≤ (N : ℝ)/l := by positivity
    nlinarith only [hBbound,hPos]
  have hFirst : cubeRoot (h : ℝ)/cubeRoot l ≤ r := by
    rw [show r = cubeRoot (N : ℝ) / cubeRoot l from
      Real.div_rpow (Nat.cast_nonneg _) hl.le _]
    exact div_le_div_of_nonneg_right hX (cubeRoot_nonneg hl.le)
  have hSum : cubeRoot (h : ℝ) / cubeRoot l + min (cubeRoot (h : ℝ)) (cubeRoot B) ≤ 3*r := by
    linarith only [hFirst,hSecond,min_le_right (cubeRoot (h : ℝ)) (cubeRoot B)]
  have hScale := mul_le_mul_of_nonneg_left hSum (show 0 ≤ 6/c by positivity)
  simpa only [coverPotential, show (6/c)*(3*r)=(18/c)*r by ring] using hScale

end QuasiKernelBounds
