import QuasiKernelBounds.SpiroRectangle
import QuasiKernelBounds.KernelExchange

set_option autoImplicit false

namespace QuasiKernelBounds

open BorelGraphMission

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- The eligible-coverage bound gives a family of at most 24 times the cube root
of the order, whose closed out-neighborhoods cover the graph. -/
theorem spiroCoveringFamily (D : Digraph V) :
    ∃ (k : ℕ) (Q : Fin k → Finset V), (k : ℝ) ≤ 24*cubeRoot (Fintype.card V : ℝ) ∧
      IsCoveringFamily D Q := by
  classical
  let score (h : ℕ) := 24*cubeRoot (h : ℝ)
  have hNonneg (h : ℕ) : 0 ≤ score h :=
    mul_nonneg (by norm_num) (cubeRoot_nonneg (Nat.cast_nonneg _))
  have hMono : Monotone score := by
    intro a b hab
    exact mul_le_mul_of_nonneg_left
      (cubeRoot_mono (Nat.cast_nonneg a) (by exact_mod_cast hab)) (by norm_num)
  have hChoose (W : Type u) [Fintype W] [DecidableEq W] (_hW : Fintype.card W ≤ Fintype.card V)
      (hNe : Nonempty W) (E : Digraph W) (_ : True) :
      ∃ Q : Finset W, OutwardQuasiKernel E Q ∧
        score ((eligibleVertices E).card - ((closedOut E Q) ∩ eligibleVertices E).card) + 1 ≤
          score (eligibleVertices E).card := by
    letI : Nonempty W := hNe
    obtain ⟨Q,hQ,hCover⟩ := SpiroCounting.spiroEligible E
    let h := (eligibleVertices E).card
    let r := ((closedOut E Q) ∩ eligibleVertices E).card
    let l := cubeRoot (iterLogFactor (h : ℝ) : ℝ)
    have hl : 0 < l := cubeRoot_pos (by exact_mod_cast iterLogFactor_pos (h:ℝ))
    have hh : 0 < h := Finset.card_pos.mpr
      ((quasiKernel_nonempty E Q hQ).mono (subset_eligibleVertices E Q hQ))
    have hrh : r ≤ h := Finset.card_le_card Finset.inter_subset_right
    have hc : 0 < (1/8:ℝ)/l := div_pos (by norm_num) hl
    have hNorm : (1/8:ℝ)/l * l = 1/8 := div_mul_cancel₀ _ hl.ne'
    have hDrop := cubeRoot_drop hc hh hrh
      (hCover := by
        change (1/8:ℝ)/l * (h:ℝ)^(2/3:ℝ) * l ≤ (r:ℝ)
        calc
          _ = ((1/8:ℝ)/l*l) * (h:ℝ)^(2/3:ℝ) := by ring
          _ ≤ _ := by rw [hNorm]; exact hCover)
    change (1/8:ℝ)/l*l ≤ 3*(cubeRoot (h:ℝ)-cubeRoot ((h-r:ℕ):ℝ)) at hDrop
    rw [hNorm] at hDrop
    refine ⟨Q,hQ,?_⟩
    change 24*cubeRoot ((h-r:ℕ):ℝ)+1 ≤ 24*cubeRoot (h:ℝ)
    linarith only [hDrop]
  obtain ⟨k,Q,hk,hQ⟩ := coveringFamily_of_potential_of_property (Fintype.card V) score
    hNonneg hMono (fun _ => True) (fun _ _ _ _ => trivial) hChoose D trivial le_rfl
  exact ⟨k,Q,hk.trans (hMono (Finset.card_le_univ _)),hQ⟩

private theorem spiro_large {n : ℕ} (hn : 0 < n) (D : Digraph (Fin n)) :
    ∃ Q : Finset (Fin n), OutwardQuasiKernel D Q ∧
      (1/64:ℝ) * (n:ℝ)^(2/3:ℝ) ≤ ((closedOut D Q).card:ℝ) := by
  classical
  obtain ⟨k,T,hk,hT,hCov⟩ := spiroCoveringFamily D
  obtain ⟨i,_⟩ := hCov ⟨0,hn⟩
  have hNe : (Finset.univ : Finset (Fin k)).Nonempty := ⟨i,Finset.mem_univ _⟩
  obtain ⟨j,_,hJ⟩ := (Finset.univ : Finset (Fin k)).exists_max_image
    (fun i => (closedOut D (T i)).card) hNe
  let m := (closedOut D (T j)).card
  have hCard : n ≤ k*m := by
    calc
      n = (Finset.univ : Finset (Fin n)).card := by simp
      _ ≤ (Finset.univ.biUnion (fun i => closedOut D (T i))).card := by
        apply Finset.card_le_card
        intro x _
        obtain ⟨i,hi⟩ := hCov x
        exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hi⟩
      _ ≤ ∑ i, (closedOut D (T i)).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin k, m := Finset.sum_le_sum hJ
      _ = _ := by simp
  let X := cubeRoot (n:ℝ)
  have hX : 0 < X := cubeRoot_pos (by exact_mod_cast hn)
  have hBound : (n:ℝ) ≤ (24*X)*(m:ℝ) := by
    have hCard' : (n:ℝ) ≤ (k:ℝ)*(m:ℝ) := by exact_mod_cast hCard
    exact hCard'.trans (mul_le_mul_of_nonneg_right (by simpa only [Fintype.card_fin] using hk)
      (Nat.cast_nonneg m))
  have hPow : X^2 ≤ 24*(m:ℝ) := by
    apply (mul_le_mul_iff_of_pos_left hX).mp
    calc
      X*X^2 = X^3 := by ring
      _ = (n:ℝ) := cubeRoot_cube (Nat.cast_nonneg n)
      _ ≤ (24*X)*(m:ℝ) := hBound
      _ = _ := by ring
  refine ⟨T j,hT j,?_⟩
  rw [← cubeRoot_sq (Nat.cast_nonneg n)]
  change (1/64:ℝ)*X^2 ≤ (m:ℝ)
  linarith only [hPow,Nat.cast_nonneg (α := ℝ) m]

private theorem spiro_small {n : ℕ} (hn : 0 < n) (D : Digraph (Fin n))
    (hSource : SourceFree D) :
    ∃ Q : Finset (Fin n), OutwardQuasiKernel D Q ∧
      (1/768:ℝ) * (n:ℝ)^(3/4:ℝ) ≤ (n:ℝ)-(Q.card:ℝ) := by
  classical
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨Q,hQ,hMin⟩ := exists_minimum_quasiKernel D
  let j := n-Q.card
  have hj : 0 < j := by simpa only [Fintype.card_fin] using omitted_pos_of_sourceFree D hSource Q hQ
  let R : Set (Fin n) := {x | x ∉ closedOut D Q}
  obtain ⟨k,T,hk,hT,hCov⟩ := spiroCoveringFamily (D.induce R)
  have hCard : n ≤ 2*j+j*k := by
    simpa only [Fintype.card_fin,j] using minimumKernel_exchange D hSource Q hQ hMin k T hT hCov
  have hR : Fintype.card R ≤ j := by
    change Fintype.card {x : Fin n // x ∉ closedOut D Q} ≤ n-Q.card
    rw [complement_closedOut_card,Finset.card_compl,Fintype.card_fin]
    exact Nat.sub_le_sub_left (Finset.card_le_card (subset_closedOut D Q)) _
  let X := cubeRoot (j:ℝ)
  have hX : 1 ≤ X := one_le_cubeRoot (by exact_mod_cast hj)
  have hkB : (k:ℝ) ≤ 24*X := hk.trans (mul_le_mul_of_nonneg_left
    (cubeRoot_mono (Nat.cast_nonneg _) (by exact_mod_cast hR)) (by norm_num))
  have hBound : (n:ℝ) ≤ 26*(j:ℝ)*X := by
    have hCard' : (n:ℝ) ≤ 2*(j:ℝ)+(j:ℝ)*(k:ℝ) := by exact_mod_cast hCard
    have hm := mul_le_mul_of_nonneg_left hkB (Nat.cast_nonneg j)
    have hxj := mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg j)
    nlinarith only [hCard',hm,hxj]
  have hCube := pow_le_pow_left₀ (Nat.cast_nonneg n) hBound 3
  rw [mul_pow,mul_pow,cubeRoot_cube (Nat.cast_nonneg j)] at hCube
  have hRpow : ((n:ℝ)^(3/4:ℝ))^4 = (n:ℝ)^3 := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  refine ⟨Q,hQ,?_⟩
  rw [← Nat.cast_sub (show Q.card ≤ n from by simpa using Finset.card_le_univ Q)]
  change (1/768:ℝ) * (n:ℝ)^(3/4:ℝ) ≤ (j:ℝ)
  apply (pow_le_pow_iff_left₀ (by positivity) (Nat.cast_nonneg j) (by decide : 4 ≠ 0)).mp
  rw [mul_pow,hRpow]
  norm_num at hCube ⊢
  nlinarith only [hCube,show 0 ≤ (j:ℝ)^4 by positivity]

/-- Spiro's stated power bounds for both quasi-kernel conjectures. -/
theorem spiroBounds (n : ℕ) (D : Digraph (Fin n)) :
    (∃ Q : Finset (Fin n), OutwardQuasiKernel D Q ∧
      (1 / 64 : ℝ) * Real.rpow (n : ℝ) (2 / 3 : ℝ) ≤ ((closedOut D Q).card : ℝ)) ∧
    (SourceFree D → ∃ Q : Finset (Fin n), OutwardQuasiKernel D Q ∧
      (1 / 768 : ℝ) * Real.rpow (n : ℝ) (3 / 4 : ℝ) ≤ (n : ℝ) - (Q.card : ℝ)) := by
  by_cases hn : 0 < n
  · exact ⟨spiro_large hn D,spiro_small hn D⟩
  · obtain rfl : n = 0 := Nat.eq_zero_of_not_pos hn
    obtain ⟨Q,hQ⟩ := existsOutwardQuasiKernel D
    have hCard : Q.card = 0 := by
      have h := Finset.card_le_univ Q
      simpa using h
    exact ⟨⟨Q,hQ,by norm_num [Real.zero_rpow]⟩,fun _ =>
      ⟨Q,hQ,by norm_num [hCard, Real.zero_rpow]⟩⟩

end QuasiKernelBounds
