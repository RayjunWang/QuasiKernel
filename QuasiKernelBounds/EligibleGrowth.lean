import QuasiKernelBounds.CoveringStructure
import QuasiKernelBounds.CoveringNumeric

set_option autoImplicit false

namespace QuasiKernelBounds

open BorelGraphMission

universe u

/-- The eligible-pool bound gives a quasi-kernel with large eligible coverage. -/
theorem eligibleGrowth_of_pool
    (hPool : ∃ b₀ : ℕ, ∃ κ : ℝ, 0 < κ ∧
      ∀ (V : Type u) [Fintype V] [DecidableEq V] (D : Digraph V), IsOriented D →
        ∀ (X : Finset V), (∀ x, Eligible D x → x ∈ X) →
          ∀ (b : ℕ), b₀ ≤ b →
            (∀ x ∈ X, (outNeighborsWithin D X x).card ≤ b) →
            ∃ Q : Finset V, OutwardQuasiKernel D Q ∧
              (X.card : ℝ) * Real.sqrt (κ * (iterLogFactor (b : ℝ) : ℝ) / (b : ℝ)) ≤
                (((closedOut D Q) ∩ X).card : ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ (V : Type u) [Fintype V] [DecidableEq V], Nonempty V →
      ∀ D : Digraph V, IsOriented D → ∃ Q : Finset V, OutwardQuasiKernel D Q ∧
        c * ((eligibleVertices D).card : ℝ) ^ (2 / 3 : ℝ) *
            cubeRoot (iterLogFactor ((eligibleVertices D).card : ℝ) : ℝ) ≤
          (((closedOut D Q) ∩ eligibleVertices D).card : ℝ) := by
  classical
  obtain ⟨b₀,κ,hκ,hPool⟩ := hPool
  let B : ℝ := max 1 (b₀ : ℝ)
  have hB : 1 ≤ B := le_max_left _ _
  let A : ℝ := max 1 (B / κ)
  have hA : 1 ≤ A := le_max_left _ _
  let C : ℝ := (iterLogFactor A : ℝ) + 4
  have hC : 0 < C := by positivity
  have hc : 0 < κ / (B * C) := div_pos hκ (mul_pos (zero_lt_one.trans_le hB) hC)
  refine ⟨cubeRoot (κ / (B * C)),cubeRoot_pos hc,?_⟩
  intro V _ _ hNe D hD
  letI : Nonempty V := hNe
  obtain ⟨Q,hQ,hMax⟩ := exists_max_eligible_coverage D
  let X := eligibleVertices D
  let h := X.card
  let r := ((closedOut D Q) ∩ X).card
  let b := max r b₀
  have hr : 1 ≤ r := by
    apply Finset.card_pos.mpr
    obtain ⟨x,hx⟩ := quasiKernel_nonempty D Q hQ
    exact ⟨x,Finset.mem_inter.mpr ⟨subset_closedOut D Q hx,subset_eligibleVertices D Q hQ hx⟩⟩
  have hrh : r ≤ h := Finset.card_le_card Finset.inter_subset_right
  have hh : 1 ≤ h := hr.trans hrh
  have hr₁ : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hh₁ : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hb₁ : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hr.trans (le_max_left r b₀)
  have hrb : (r : ℝ) ≤ (b : ℝ) := by exact_mod_cast le_max_left r b₀
  have hbB : (b : ℝ) ≤ B * (r : ℝ) := by
    change (↑(max r b₀) : ℝ) ≤ _
    rw [Nat.cast_max]
    apply max_le
    · simpa only [one_mul] using mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg r)
    · exact (le_max_right (1 : ℝ) (b₀ : ℝ)).trans
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hr₁ (zero_le_one.trans hB))
  have hDegree (x : V) (hx : x ∈ X) : (outNeighborsWithin D X x).card ≤ b := by
    obtain ⟨T,hT,hxT⟩ := (mem_eligibleVertices D x).mp hx
    have hsub : outNeighborsWithin D X x ⊆ closedOut D T ∩ X := by
      intro y hy
      have hy' : y ∈ X ∧ D.Arc x y := Finset.mem_filter.mp hy
      exact Finset.mem_inter.mpr ⟨(mem_closedOut _ _ _).mpr (Or.inr ⟨x,hxT,hy'.2⟩),hy'.1⟩
    exact (Finset.card_le_card hsub).trans ((hMax T hT).trans (le_max_left r b₀))
  obtain ⟨T,hT,hCover⟩ := hPool V D hD X (fun x hx => (mem_eligibleVertices D x).mpr hx)
    b (le_max_right r b₀) hDegree
  have hCoverR : (h : ℝ) * Real.sqrt (κ * (iterLogFactor (b : ℝ) : ℝ) / (b : ℝ)) ≤ r :=
    hCover.trans (by exact_mod_cast hMax T hT)
  have hℓr : (1 : ℝ) ≤ (iterLogFactor (r : ℝ) : ℝ) := by
    exact_mod_cast iterLogFactor_pos (r : ℝ)
  have hℓrb : (iterLogFactor (r : ℝ) : ℝ) ≤ (iterLogFactor (b : ℝ) : ℝ) := by
    exact_mod_cast iterLogFactor_mono hrb
  have hSq := pow_le_pow_left₀ (by positivity : 0 ≤
    (h : ℝ) * Real.sqrt (κ * (iterLogFactor (b : ℝ) : ℝ) / (b : ℝ))) hCoverR 2
  rw [mul_pow, Real.sq_sqrt (by positivity), ←mul_div_assoc] at hSq
  have hBase : κ * (h : ℝ)^2 * (iterLogFactor (r : ℝ) : ℝ) ≤ B * (r : ℝ)^3 := by
    calc
      _ ≤ κ * (h : ℝ)^2 * (iterLogFactor (b : ℝ) : ℝ) :=
        mul_le_mul_of_nonneg_left hℓrb (by positivity)
      _ = (h : ℝ)^2 * (κ * (iterLogFactor (b : ℝ) : ℝ)) := by ring
      _ ≤ (r : ℝ)^2 * (b : ℝ) := (div_le_iff₀ (zero_lt_one.trans_le hb₁)).mp hSq
      _ ≤ (r : ℝ)^2 * (B * (r : ℝ)) := mul_le_mul_of_nonneg_left hbB (sq_nonneg _)
      _ = _ := by ring
  have hH : (h : ℝ) ≤ A * ((r : ℝ)^2)^2 := by
    have hhSq : (h : ℝ) ≤ (h : ℝ)^2 := by
      nlinarith only [mul_le_mul_of_nonneg_left hh₁ (Nat.cast_nonneg h)]
    have hHκ : (h : ℝ) * κ ≤ B * (r : ℝ)^3 := by
      have h₂ := mul_le_mul_of_nonneg_right hhSq hκ.le
      have h₃ := mul_le_mul_of_nonneg_left hℓr (show 0 ≤ κ * (h : ℝ)^2 by positivity)
      nlinarith only [hBase,h₂,h₃]
    calc
      (h : ℝ) ≤ (B * (r : ℝ)^3) / κ := (le_div_iff₀ hκ).mpr hHκ
      _ = (B / κ) * (r : ℝ)^3 := by ring
      _ ≤ A * (r : ℝ)^3 := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ ≤ A * ((r : ℝ)^2)^2 := by
        apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hA)
        rw [← pow_mul]
        exact pow_le_pow_right₀ hr₁ (by decide : 3 ≤ 2 * 2)
  have hℓhr := iterLogFactor_le_add_of_le_smul_sq hA (one_le_pow₀ hr₁) hH
  have hℓrr := iterLogFactor_le_succ_of_le_pow hr₁ (le_rfl : (r : ℝ)^2 ≤ (r : ℝ)^2)
  have hℓh : (iterLogFactor (h : ℝ) : ℝ) ≤ C * (iterLogFactor (r : ℝ) : ℝ) := by
    have hNat : iterLogFactor (h : ℝ) ≤ iterLogFactor (r : ℝ) + iterLogFactor A + 3 := by omega
    have hReal : (iterLogFactor (h : ℝ) : ℝ) ≤
        (iterLogFactor (r : ℝ) : ℝ) + (iterLogFactor A : ℝ) + 3 := by exact_mod_cast hNat
    have hall := mul_le_mul_of_nonneg_left hℓr
      (by positivity : 0 ≤ (iterLogFactor A : ℝ) + 3)
    unfold C
    nlinarith only [hReal,hall]
  have hProd : (κ / (B * C)) * (h : ℝ)^2 * (iterLogFactor (h : ℝ) : ℝ) ≤ (r : ℝ)^3 := by
    apply (mul_le_mul_iff_of_pos_right (mul_pos (zero_lt_one.trans_le hB) hC)).mp
    field_simp
    have hmul := mul_le_mul_of_nonneg_left hℓh (show 0 ≤ κ * (h : ℝ)^2 by positivity)
    have hCBase := mul_le_mul_of_nonneg_right hBase hC.le
    nlinarith only [hmul,hCBase]
  refine ⟨Q,hQ,?_⟩
  change cubeRoot (κ / (B * C)) * (h : ℝ)^(2 / 3 : ℝ) *
    cubeRoot (iterLogFactor (h : ℝ) : ℝ) ≤ (r : ℝ)
  apply (pow_le_pow_iff_left₀ (by positivity) (Nat.cast_nonneg r) (by decide : 3 ≠ 0)).mp
  rw [← cubeRoot_sq (Nat.cast_nonneg h), mul_pow, mul_pow,
    cubeRoot_cube hc.le, pow_right_comm (cubeRoot (h : ℝ)) 2 3,
    cubeRoot_cube (Nat.cast_nonneg h), cubeRoot_cube (Nat.cast_nonneg _)]
  exact hProd

end QuasiKernelBounds
