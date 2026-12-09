import QuasiKernelBounds.CoveringStructure
import QuasiKernelBounds.CoveringNumeric
import QuasiKernelBounds.KernelExchange

set_option autoImplicit false

namespace QuasiKernelBounds

open BorelGraphMission
open scoped BigOperators

universe u

/-- The bound on the number of quasi-kernels needed for one-step coverage. -/
def CoveringFamilyBound (C : ℝ) : Prop :=
  ∀ (N n : ℕ), 1 ≤ N → n ≤ N → ∀ D : Digraph (Fin n),
    ∃ (k : ℕ) (Q : Fin k → Finset (Fin n)),
      (k : ℝ) ≤ C * cubeRoot ((N : ℝ) / (iterLogFactor (N : ℝ) : ℝ)) ∧
      IsCoveringFamily D Q

/-- The main pair of asymptotic bounds, with separate quasi-kernel witnesses. -/
def IteratedLogarithmBounds : Prop :=
  ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ D : Digraph (Fin n),
      (∃ Q : Finset (Fin n), OutwardQuasiKernel D Q ∧
        c₁ * Real.rpow (n : ℝ) (2 / 3 : ℝ) *
          Real.rpow (iterLogFactor (n : ℝ) : ℝ) (1 / 3 : ℝ) ≤
          ((closedOut D Q).card : ℝ)) ∧
      (SourceFree D → ∃ Q : Finset (Fin n), OutwardQuasiKernel D Q ∧
        c₂ * Real.rpow (n : ℝ) (3 / 4 : ℝ) *
          Real.rpow (iterLogFactor (n : ℝ) : ℝ) (1 / 4 : ℝ) ≤
          (n : ℝ) - (Q.card : ℝ))

theorem coveringFamily_for_fintype {C : ℝ} (hC : CoveringFamilyBound C)
    {V : Type u} [Fintype V] (D : Digraph V) {N : ℕ} (hN : 1 ≤ N) (hV : Fintype.card V ≤ N) :
    ∃ (k : ℕ) (Q : Fin k → Finset V),
      (k : ℝ) ≤ C * cubeRoot ((N : ℝ) / (iterLogFactor (N : ℝ) : ℝ)) ∧
      IsCoveringFamily D Q := by
  let e := (Fintype.equivFin V).symm
  obtain ⟨k,T,hk,hT,hCover⟩ := hC N _ hN hV (relabel e D)
  refine ⟨k,fun i => (T i).map e.toEmbedding,hk,fun i => (quasiKernel_relabel_iff e D _).mp (hT i),?_⟩
  intro x
  obtain ⟨y,rfl⟩ := e.surjective x
  obtain ⟨i,hi⟩ := hCover y
  exact ⟨i,(closedOut_map_relabel e D (T i)) ▸ (mem_map_relabel e _ _).mpr hi⟩

private theorem large_from_cover {C : ℝ} (hC : 0 < C) (hFam : CoveringFamilyBound C)
    {n : ℕ} (hn : 1 ≤ n) (D : Digraph (Fin n)) :
    ∃ Q : Finset (Fin n), OutwardQuasiKernel D Q ∧
      (1/C) * ((n : ℝ) ^ (2 / 3 : ℝ)) * cubeRoot (iterLogFactor (n : ℝ) : ℝ) ≤
        ((closedOut D Q).card : ℝ) := by
  classical
  obtain ⟨k,T,hk,hT,hCover⟩ := hFam n n hn le_rfl D
  obtain ⟨i,hi⟩ := hCover ⟨0,hn⟩
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨i,Finset.mem_univ i⟩
  obtain ⟨j,_,hJ⟩ := (Finset.univ : Finset (Fin k)).exists_max_image
    (fun i => (closedOut D (T i)).card) hne
  let m := (closedOut D (T j)).card
  have hCard : n ≤ k*m := by
    calc
      n = (Finset.univ : Finset (Fin n)).card := by simp
      _ ≤ (Finset.univ.biUnion (fun i => closedOut D (T i))).card := by
        apply Finset.card_le_card
        intro x _
        obtain ⟨i,hi⟩ := hCover x
        exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hi⟩
      _ ≤ ∑ i, (closedOut D (T i)).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin k, m := Finset.sum_le_sum hJ
      _ = _ := by simp
  let l : ℝ := iterLogFactor (n : ℝ)
  let R := cubeRoot ((n : ℝ)/l)
  have hl : 0 < l := by dsimp [l]; exact_mod_cast iterLogFactor_pos (n : ℝ)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hR : 0 < R := cubeRoot_pos (div_pos hn' hl)
  have hCard' : (n : ℝ) ≤ (k : ℝ) * m := by exact_mod_cast hCard
  have hb : (n : ℝ) ≤ (m : ℝ) * (C * R) := by
    have h := hCard'.trans (mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg m))
    simpa only [mul_comm] using h
  refine ⟨T j,hT j,?_⟩
  apply (mul_le_mul_iff_of_pos_right (mul_pos hC hR)).mp
  have hRoot : ((n : ℝ) ^ (2/3 : ℝ)) * cubeRoot (n : ℝ) = (n : ℝ) := by
    change (n : ℝ) ^ (2/3 : ℝ) * (n : ℝ) ^ (1/3 : ℝ) = _
    rw [← Real.rpow_add hn', show (2/3 : ℝ) + 1/3 = 1 by norm_num, Real.rpow_one]
  have hBalance : ((n : ℝ) ^ (2/3 : ℝ)) * cubeRoot l * R = (n : ℝ) := by
    rw [show R = cubeRoot (n : ℝ) / cubeRoot l from Real.div_rpow hn'.le hl.le _]
    have hne : cubeRoot l ≠ 0 := (cubeRoot_pos hl).ne'
    calc
      _ = ((n : ℝ) ^ (2/3 : ℝ)) * cubeRoot (n : ℝ) := by field_simp
      _ = _ := hRoot
  calc
    _ = ((n : ℝ) ^ (2/3 : ℝ)) * cubeRoot l * R := by
      change 1/C * ((n : ℝ) ^ (2/3 : ℝ)) * cubeRoot l * (C * R) = _
      field_simp
    _ = n := hBalance
    _ ≤ _ := hb

private noncomputable def smallConstant (C : ℝ) : ℝ :=
  let A := C+4
  let M : ℝ := (iterLogFactor A : ℝ) + 3
  (1 / (A^3 * M)) ^ (1/4 : ℝ)

private theorem smallConstant_pos {C : ℝ} (hC : 0 < C) : 0 < smallConstant C := by
  unfold smallConstant
  positivity

private theorem small_arithmetic {C : ℝ} (hC : 0 < C) {n j k : ℕ}
    (hj : 0 < j)
    (hk : (k : ℝ) ≤ C * cubeRoot ((j : ℝ) / (iterLogFactor (j : ℝ) : ℝ)))
    (hExchange : n ≤ 2*j+j*k) :
    smallConstant C * ((n : ℝ) ^ (3/4 : ℝ)) *
      ((iterLogFactor (n : ℝ) : ℝ) ^ (1/4 : ℝ)) ≤ (j : ℝ) := by
  let A := C + 4
  let l : ℝ := iterLogFactor (j : ℝ)
  let L : ℝ := iterLogFactor (n : ℝ)
  let M : ℝ := (iterLogFactor A : ℝ) + 3
  let u := cubeRoot ((j : ℝ)/l)
  have hA : 1 ≤ A := by dsimp [A]; linarith only [hC]
  have hj₁ : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hj₀ : (0:ℝ) < j := zero_lt_one.trans_le hj₁
  have hl : 1 ≤ l := by dsimp [l]; exact_mod_cast iterLogFactor_pos (j : ℝ)
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  have hL₀ : 0 ≤ L := Nat.cast_nonneg _
  have hM : 0 < M := by dsimp [M]; positivity
  have hlupper : l ≤ 2*(j : ℝ) := by
    have hCei := iterLogFactor_le_ceil_succ (j : ℝ)
    rw [Nat.ceil_natCast] at hCei
    dsimp [l]
    exact_mod_cast (show iterLogFactor (j : ℝ) ≤ 2*j by omega)
  have hu₀ : 0 ≤ u := cubeRoot_nonneg (div_nonneg hj₀.le hl₀.le)
  have hu : (1/2 : ℝ) ≤ u := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) hu₀
    have ht : (1/2 : ℝ) ≤ (j : ℝ)/l := (le_div_iff₀ hl₀).mpr (by linarith only [hlupper])
    rw [cubeRoot_cube (div_nonneg hj₀.le hl₀.le)]
    linarith only [ht]
  have huj : u ≤ (j : ℝ) := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) hj₀.le
    rw [cubeRoot_cube (div_nonneg hj₀.le hl₀.le)]
    have hjl : (j : ℝ) / l ≤ (j : ℝ) := div_le_self hj₀.le hl
    have hjp : (j : ℝ) ≤ (j : ℝ)^3 := by
      simpa only [pow_one] using pow_le_pow_right₀ hj₁ (by decide : 1 ≤ (3:ℕ))
    exact hjl.trans hjp
  have hN : (n : ℝ) ≤ A*(j : ℝ)*u := by
    have hE : (n : ℝ) ≤ 2*(j : ℝ)+(j : ℝ)*k := by exact_mod_cast hExchange
    have hK := mul_le_mul_of_nonneg_left hk hj₀.le
    have hU := mul_le_mul_of_nonneg_left hu (show 0 ≤ 4*(j : ℝ) by positivity)
    linarith only [hE,hK,hU,show A*(j : ℝ)*u = (j : ℝ)*(C*u) + (4*(j : ℝ))*u by dsimp [A]; ring,
      show (4*(j : ℝ))*(1/2 : ℝ) = 2*(j : ℝ) by ring]
  have hLog : L ≤ M*l := by
    have hNJ : (n : ℝ) ≤ A*(j : ℝ)^2 := by
      calc
        _ ≤ A*(j : ℝ)*u := hN
        _ ≤ (A*(j : ℝ))*(j : ℝ) := mul_le_mul_of_nonneg_left huj (by positivity)
        _ = _ := by ring
    have h := iterLogFactor_le_add_of_le_smul_sq hA hj₁ hNJ
    have h' : L ≤ l + (iterLogFactor A : ℝ) + 2 := by dsimp [L,l]; exact_mod_cast h
    have hZ := mul_le_mul_of_nonneg_left hl (show 0 ≤ (iterLogFactor A : ℝ)+2 by positivity)
    linarith only [h',hZ,show M*l = l + ((iterLogFactor A : ℝ)+2)*l by dsimp [M]; ring,
      show ((iterLogFactor A : ℝ)+2)*1 = (iterLogFactor A : ℝ)+2 by ring]
  have hP : (n : ℝ)^3 * l ≤ A^3 * (j : ℝ)^4 := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg n) hN 3
    rw [mul_pow,mul_pow,cubeRoot_cube (div_nonneg hj₀.le hl₀.le)] at h
    have he := mul_le_mul_of_nonneg_right h hl₀.le
    have ht : A^3 * (j : ℝ)^3 * ((j : ℝ) / l) * l = A^3 * (j : ℝ)^4 := by
      field_simp
      <;> ring
    rwa [ht] at he
  have hPL : (n : ℝ)^3 * L ≤ (A^3*M) * (j : ℝ)^4 := by
    calc
      _ ≤ (n : ℝ)^3 * (M*l) := mul_le_mul_of_nonneg_left hLog (by positivity)
      _ = M * ((n : ℝ)^3*l) := by ring
      _ ≤ M * (A^3*(j : ℝ)^4) := mul_le_mul_of_nonneg_left hP hM.le
      _ = _ := by ring
  have hDen : 0 < A^3*M := by positivity
  have hp₁ : ((n : ℝ) ^ (3/4 : ℝ))^4 = (n : ℝ)^3 := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  have hp₂ : (L ^ (1/4 : ℝ))^4 = L := by
    rw [← Real.rpow_mul_natCast hL₀]
    norm_num
  have hp₃ : smallConstant C ^ 4 = 1/(A^3*M) := by
    change ((1/(A^3*M)) ^ (1/4 : ℝ))^4 = _
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ (1/(A^3*M) : ℝ))]
    norm_num
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) hj₀.le
  rw [mul_pow,mul_pow,hp₁,hp₃]
  change 1 / (A^3*M) * (n : ℝ)^3 * (L ^ (1/4 : ℝ))^4 ≤ _
  rw [hp₂]
  rw [show 1 / (A^3*M) * (n : ℝ)^3 * L = ((n : ℝ)^3 * L)/(A^3*M) by ring]
  exact (div_le_iff₀ hDen).mpr (by simpa only [mul_comm] using hPL)

theorem iteratedLogarithmBounds_of_coveringFamily
    (hCovering : ∃ C : ℝ, 0 < C ∧ CoveringFamilyBound C) : IteratedLogarithmBounds := by
  classical
  obtain ⟨C,hC,hFam⟩ := hCovering
  refine ⟨1/C,smallConstant C,div_pos one_pos hC,smallConstant_pos hC,1,fun n hn D => ?_⟩
  refine ⟨large_from_cover hC hFam hn D,fun hSource => ?_⟩
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨Q,hQ,hMin⟩ := exists_minimum_quasiKernel D
  let j := n - Q.card
  have hj : 0 < j := by simpa only [Fintype.card_fin] using omitted_pos_of_sourceFree D hSource Q hQ
  have hFar : Fintype.card {x : Fin n // x ∉ closedOut D Q} ≤ j := by
    rw [complement_closedOut_card,Finset.card_compl,Fintype.card_fin]
    exact Nat.sub_le_sub_left (Finset.card_le_card (subset_closedOut D Q)) _
  obtain ⟨k,T,hk,hT,hCover⟩ := coveringFamily_for_fintype hFam
    (D.induce {x | x ∉ closedOut D Q}) hj hFar
  have h := minimumKernel_exchange D hSource Q hQ hMin k T hT hCover
  simp only [Fintype.card_fin] at h
  have hNum := small_arithmetic hC hj hk h
  refine ⟨Q,hQ,?_⟩
  have hQcard : Q.card ≤ n := by simpa only [Fintype.card_fin] using Finset.card_le_univ Q
  simpa only [j,Nat.cast_sub hQcard] using hNum

end QuasiKernelBounds
