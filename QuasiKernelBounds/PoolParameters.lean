import QuasiKernelBounds.IterLog
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

set_option autoImplicit false

namespace QuasiKernelBounds

/-- Explicit large-degree parameters for the eligible-pool sampling argument. -/
theorem pool_sampling_parameters (c d₀ : ℝ) (hc : 0 < c) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ b₀ : ℕ, ∀ b : ℕ, b₀ ≤ b →
      ∃ p t : ℝ,
        let a : ℝ := Real.sqrt (κ * (iterLogFactor (b : ℝ) : ℝ) / b)
        0 < b ∧ 0 < a ∧ a ^ 2 ≤ 1 ∧ 0 < p ∧ p ≤ 1 ∧ 1 ≤ t ∧ p * t ≤ a ∧
        Real.exp 2 / (a ^ 2 * t ^ (32 : ℕ)) ≤ p / 4 ∧
        d₀ ≤ 8 * p * (b : ℝ) ∧
        ∀ x y : ℝ, 0 ≤ x → p * x / 2 ≤ y →
          32 * (a ^ 2 * x) ≤
            c * y * (iterLogFactor (8 * p * (b : ℝ)) : ℝ) / (8 * p * (b : ℝ)) := by
  let κ : ℝ := min 1 (c / 2000)
  have hκ : 0 < κ := lt_min zero_lt_one (by positivity)
  have hκ₁ : κ ≤ 1 := min_le_left _ _
  have hκc : κ ≤ c / 2000 := min_le_right _ _
  let M : ℝ := max 16 (max (1 / Real.sqrt κ) (max d₀ (4 * Real.exp 2 / κ)))
  have hM16 : 16 ≤ M := le_max_left _ _
  have hMκ : 1 / Real.sqrt κ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hMd : d₀ ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hMe : 4 * Real.exp 2 / κ ≤ M :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hMpos : 0 < M := (by norm_num : (0 : ℝ) < 16).trans_le hM16
  obtain ⟨b₀, hb₀⟩ := exists_nat_gt (M ^ (8 : ℕ))
  refine ⟨κ,hκ,b₀,?_⟩
  intro b hb
  let B : ℝ := b
  have hB : M ^ (8 : ℕ) < B := hb₀.trans_le (show (b₀ : ℝ) ≤ (b : ℝ) from by exact_mod_cast hb)
  have hBpos : 0 < B := (pow_pos hMpos _).trans hB
  let z : ℝ := Real.rpow B (1 / 8 : ℝ)
  have hzpos : 0 < z := Real.rpow_pos_of_pos hBpos _
  have hzPow : z ^ (8 : ℕ) = B := by
    dsimp [z]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hBpos.le]
    norm_num
  have hMz : M ≤ z := by
    by_contra! h
    have hw := pow_lt_pow_left₀ h hzpos.le (show (8 : ℕ) ≠ 0 by decide)
    rw [hzPow] at hw
    linarith
  have hz16 : 16 ≤ z := hM16.trans hMz
  have hz1 : 1 ≤ z := (by norm_num : (1 : ℝ) ≤ 16).trans hz16
  let p : ℝ := 1 / z ^ (6 : ℕ)
  have hp : 0 < p := by positivity
  have hp₁ : p ≤ 1 := by
    exact (div_le_one₀ (pow_pos hzpos _)).2 (one_le_pow₀ hz1)
  have hpb : p * B = z ^ 2 := by
    rw [← hzPow]
    dsimp [p]
    field_simp
  let L : ℝ := iterLogFactor B
  have hL : 1 ≤ L := by
    change (1 : ℝ) ≤ (iterLogFactor B : ℝ)
    exact_mod_cast Nat.succ_le_of_lt (iterLogFactor_pos B)
  have hBLog : iterLogFactor B ≤ iterLogFactor (z^2) + 2 := by
    have h1 : (1 : ℝ) ≤ (z^2)^2 := one_le_pow₀ (one_le_pow₀ hz1)
    have h2 : (1 : ℝ) ≤ z^2 := one_le_pow₀ hz1
    have hzB : B ≤ ((z^2)^2)^2 := by rw [← hzPow]; ring_nf; exact le_rfl
    have hFirst := iterLogFactor_le_succ_of_le_pow h1 hzB
    have hSecond := iterLogFactor_le_succ_of_le_pow h2 (show (z^2)^2 ≤ (z^2)^2 from le_rfl)
    omega
  have hzLog : iterLogFactor B ≤ ⌈z⌉₊ + 4 := by
    have hFirst := iterLogFactor_le_succ_of_le_pow hz1 (show z^2 ≤ z^2 from le_rfl)
    have hSecond := iterLogFactor_le_ceil_succ z
    omega
  have hLupper : L ≤ 2 * z := by
    have hLower : L ≤ (⌈z⌉₊ : ℝ) + 4 := by
      change (iterLogFactor B : ℝ) ≤ (⌈z⌉₊ : ℝ) + 4
      exact_mod_cast hzLog
    linarith [(Nat.ceil_lt_add_one hzpos.le).le]
  let a : ℝ := Real.sqrt (κ * L / B)
  have hA : 0 < a := Real.sqrt_pos.2 (by positivity)
  have hASq : a ^ 2 = κ * L / B := Real.sq_sqrt (by positivity)
  have hASq₁ : a ^ 2 ≤ 1 := by
    rw [hASq]
    apply (div_le_one₀ hBpos).mpr
    calc
      κ * L ≤ 1 * (2 * z) := mul_le_mul hκ₁ hLupper (by positivity) zero_le_one
      _ ≤ z ^ (2 : ℕ) := by nlinarith [mul_nonneg (show 0 ≤ z - 2 by linarith) hzpos.le]
      _ ≤ z ^ (8 : ℕ) := pow_le_pow_right₀ hz1 (by decide)
      _ = B := hzPow
  have hPT : p * z ≤ a := by
    have hK : 1 ≤ Real.sqrt κ * z :=
      (div_le_iff₀ (Real.sqrt_pos.2 hκ)).mp (hMκ.trans hMz) |>.trans_eq (by ring)
    have hKsq : 1 ≤ κ * z ^ 2 := by
      calc
        (1 : ℝ) = 1 ^ (2 : ℕ) := by norm_num
        _ ≤ (Real.sqrt κ * z) ^ (2 : ℕ) := pow_le_pow_left₀ zero_le_one hK _
        _ = κ * z ^ 2 := by rw [mul_pow, Real.sq_sqrt hκ.le]
    have hKsqL : 1 ≤ κ * L * z ^ 2 :=
      hKsq.trans (mul_le_mul_of_nonneg_right
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hL hκ.le) (by positivity))
    apply (sq_le_sq₀ (by positivity) hA.le).mp
    rw [hASq, ← hzPow]
    apply (le_div_iff₀ (pow_pos hzpos _)).mpr
    calc
      (p*z)^2 * z ^ (8 : ℕ) = 1 / z ^ (2 : ℕ) := by
        dsimp [p]
        field_simp
      _ ≤ κ * L := (div_le_iff₀ (pow_pos hzpos _)).mpr hKsqL
  have hTail : Real.exp 2 / (a^2 * z ^ (32 : ℕ)) ≤ p / 4 := by
    apply (div_le_iff₀ (by positivity : 0 < a^2 * z ^ (32 : ℕ))).mpr
    have hE : 4 * Real.exp 2 ≤ κ * z := by
      have h := (div_le_iff₀ hκ).mp (hMe.trans hMz)
      simpa only [mul_comm z κ] using h
    calc
      Real.exp 2 ≤ κ * z / 4 := by linarith
      _ ≤ κ * z ^ (18 : ℕ) / 4 := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_self_pow₀ hz1 (by decide)) hκ.le) (by norm_num)
      _ ≤ κ * L * z ^ (18 : ℕ) / 4 := by
        have hL' := mul_le_mul_of_nonneg_left hL hκ.le
        rw [mul_one] at hL'
        gcongr
      _ = p / 4 * (a^2 * z ^ (32 : ℕ)) := by
        rw [hASq, ← hzPow]
        dsimp only [p]
        field_simp
  let deg := 8 * p * B
  have hDegEq : deg = 8 * z^2 := by
    change 8*p*B = _
    rw [mul_assoc,hpb]
  have hDegPos : 0 < deg := by positivity
  have hLogDeg : L ≤ 3 * (iterLogFactor deg : ℝ) := by
    have hdeg : z^2 ≤ deg := by rw [hDegEq]; linarith [sq_nonneg z]
    have hmono := iterLogFactor_mono hdeg
    have hdegLogPos := iterLogFactor_pos deg
    have hGoal : iterLogFactor B ≤ 3 * iterLogFactor deg := by omega
    change (iterLogFactor B : ℝ) ≤ 3 * (iterLogFactor deg : ℝ)
    exact_mod_cast hGoal
  have hBase : d₀ ≤ deg := by
    rw [hDegEq]
    have hq : d₀ ≤ z := hMd.trans hMz
    nlinarith [mul_nonneg (show 0 ≤ z - 1 by linarith) hzpos.le]
  refine ⟨p,z,by exact_mod_cast (show 0 < (b : ℝ) from hBpos),hA,hASq₁,hp,hp₁,hz1,hPT,hTail,hBase,?_⟩
  intro x y hx hy
  have hy₀ : 0 ≤ y := (by positivity : 0 ≤ p*x/2).trans hy
  change 32 * (a^2 * x) ≤ c*y* (iterLogFactor deg : ℝ) / deg
  have hCoeLe : 32 * κ ≤ c / 48 := by linarith
  calc
    _ = (32 * κ) * x * L / B := by rw [hASq]; ring
    _ ≤ (c/48) * x * L / B := by gcongr
    _ = c * (p*x/2) * (L/3) / deg := by
      dsimp [deg]
      field_simp [ne_of_gt hp,ne_of_gt hBpos]
      <;> ring
    _ ≤ c * y * (iterLogFactor deg : ℝ) / deg := by
      have h := (div_le_iff₀ (by norm_num : (0 : ℝ) < 3)).mpr
        (by simpa only [mul_comm (3 : ℝ)] using hLogDeg)
      gcongr

end QuasiKernelBounds
