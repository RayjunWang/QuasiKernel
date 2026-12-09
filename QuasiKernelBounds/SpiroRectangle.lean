import QuasiKernelBounds.SpiroRegions
import QuasiKernelBounds.CoveringNumeric

set_option autoImplicit false

namespace QuasiKernelBounds.SpiroCounting

open BorelGraphMission

universe u v

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- A row of pivot quasi-kernels with disjoint arc heads, covered by one quasi-kernel. -/
theorem load_row (D : Digraph V) {r : ℕ}
    (hr : ∀ Q : Finset V, OutwardQuasiKernel D Q →
      ((closedOut D Q) ∩ eligibleVertices D).card ≤ r) (s β : ℕ) :
    ∀ (W : Type v) [Fintype W] [DecidableEq W] (e : W ↪ V), Liftable D e →
      s*r+β ≤ (remaining D e).card →
      ∃ Q : Finset W, OutwardQuasiKernel (embedded D e) Q ∧
        ∃ H : Finset V, H ⊆ (closedOut (embedded D e) Q).map e ∧ H ⊆ remaining D e ∧
          s*β ≤ load D H := by
  classical
  induction s with
  | zero =>
    intro W _ _ e _ _
    obtain ⟨Q,hQ⟩ := existsOutwardQuasiKernel (embedded D e)
    exact ⟨Q,hQ,∅,Finset.empty_subset _,Finset.empty_subset _,by simp⟩
  | succ s ih =>
    intro W _ _ e hLift hBudget
    let E := embedded D e
    obtain ⟨I,hI,hImax⟩ := exists_maximal_kernel E
    obtain ⟨P,hP,hIP⟩ := hLift I hI
    have hIEligible := hIP.trans (subset_eligibleVertices D P hP)
    have hDelete := remaining_residual_le_loss D e hLift hr I hI
    have hChild : s*r+β ≤ (remaining D (residualEmbedding D e I)).card := by
      rw [Nat.succ_mul] at hBudget
      omega
    have hLiftChild := liftable_residual D e hLift I hI.1
    obtain ⟨T,hT,H,hHT,hHR,hH⟩ :=
      ih (Residual D e I) (residualEmbedding D e I) hLiftChild hChild
    obtain ⟨Q,hQ,hTQ,hIQ⟩ := liftQuasiKernel E I hI.1 T hT
    have hHI : H ⊆ remaining D e \ (closedOut E I).map e := by
      exact (remaining_residual D e I) ▸ hHR
    have hIMap : I.map e ⊆ (closedOut E I).map e :=
      Finset.map_subset_map.mpr (subset_closedOut E I)
    have hDis : Disjoint (I.map e) H := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      exact (Finset.mem_sdiff.mp (hHI hy)).2 (hIMap hx)
    have hILoad : β ≤ load D (I.map e) :=
      (by omega : β ≤ (remaining D (residualEmbedding D e I)).card).trans
        (load_pivot_ge_remaining D e I hImax hIEligible)
    have hHClosed : H ⊆ (closedOut E Q).map e := by
      intro x hx
      obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp (hHT hx)
      refine Finset.mem_map.mpr ⟨z.val,(mem_closedOut _ _ _).mpr ?_,rfl⟩
      rcases (mem_closedOut _ _ _).mp hz with hzT | ⟨y,hyT,hyz⟩
      · exact Or.inl (hTQ (Finset.mem_map.mpr ⟨z,hzT,rfl⟩))
      · exact Or.inr ⟨y.val,hTQ (Finset.mem_map.mpr ⟨y,hyT,rfl⟩),hyz⟩
    have hIRemaining : I.map e ⊆ remaining D e := by
      intro x hx
      exact Finset.mem_inter.mpr
        ⟨Finset.map_subset_map.mpr (Finset.subset_univ I) hx,hIEligible hx⟩
    refine ⟨Q,hQ,I.map e ∪ H,Finset.union_subset (Finset.map_subset_map.mpr hIQ) hHClosed,
      Finset.union_subset hIRemaining (hHI.trans Finset.sdiff_subset),?_⟩
    rw [load_union D hDis,Nat.succ_mul]
    omega

/-- The rows have disjoint heads because each earlier row is removed before the next. -/
theorem load_rectangle (D : Digraph V) {r : ℕ}
    (hr : ∀ Q : Finset V, OutwardQuasiKernel D Q →
      ((closedOut D Q) ∩ eligibleVertices D).card ≤ r) (k s β : ℕ) :
    ∀ (W : Type v) [Fintype W] [DecidableEq W] (e : W ↪ V), Liftable D e →
      (k+s)*r+β ≤ (remaining D e).card →
      ∃ H : Finset V, H ⊆ remaining D e ∧ k*(s*β) ≤ load D H := by
  classical
  induction k with
  | zero =>
    intro W _ _ e _ _
    exact ⟨∅,Finset.empty_subset _,by simp⟩
  | succ k ih =>
    intro W _ _ e hLift hBudget
    have hRowBudget : s*r+β ≤ (remaining D e).card := by
      rw [Nat.add_mul] at hBudget
      omega
    obtain ⟨Q,hQ,P,hPQ,hPR,hP⟩ := load_row D hr s β W e hLift hRowBudget
    have hLoss := remaining_residual_le_loss D e hLift hr Q hQ
    have hChildBudget : (k+s)*r+β ≤ (remaining D (residualEmbedding D e Q)).card := by
      rw [show k.succ+s = (k+s)+1 by omega, Nat.add_mul,one_mul] at hBudget
      omega
    obtain ⟨H,hHR,hH⟩ :=
      ih (Residual D e Q) (residualEmbedding D e Q) (liftable_residual D e hLift Q hQ.1) hChildBudget
    have hH' : H ⊆ remaining D e \ (closedOut (embedded D e) Q).map e := by
      exact (remaining_residual D e Q) ▸ hHR
    have hDis : Disjoint P H := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      exact (Finset.mem_sdiff.mp (hH' hy)).2 (hPQ hx)
    refine ⟨P ∪ H,Finset.union_subset hPR (hH'.trans Finset.sdiff_subset),?_⟩
    rw [load_union D hDis,Nat.succ_mul]
    omega

private theorem load_at_most (D : Digraph V) {r : ℕ}
    (hr : ∀ Q : Finset V, OutwardQuasiKernel D Q →
      ((closedOut D Q) ∩ eligibleVertices D).card ≤ r) (H : Finset V) :
    load D H ≤ r*(eligibleVertices D).card := by
  classical
  apply (load_le_total _ _).trans
  apply poolArcs_card_le
  intro x hx
  obtain ⟨T,hT,hxT⟩ := (mem_eligibleVertices D x).mp hx
  apply (Finset.card_le_card ?_).trans (hr T hT)
  intro y hy
  have h : y ∈ eligibleVertices D ∧ D.Arc x y := Finset.mem_filter.mp hy
  exact Finset.mem_inter.mpr ⟨(mem_closedOut _ _ _).mpr (Or.inr ⟨x,hxT,h.2⟩),h.1⟩

private theorem rectangle_numeric {h r : ℕ} (hh : 0 < h) (hr : 0 < r)
    (hv : ∀ k β : ℕ, (k+k)*r+β ≤ h → k*(k*β) ≤ r*h) :
    (h : ℝ)^2 ≤ 512 * (r : ℝ)^3 := by
  have hhr : 0 < (h:ℝ) := by exact_mod_cast hh
  have hrr : (1:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
  have hrr' : 0 < (r:ℝ) := zero_lt_one.trans_le hrr
  by_cases hSmall : h < 4*r
  · have hb : (h:ℝ) ≤ 4*(r:ℝ) := by exact_mod_cast hSmall.le
    have hsq := pow_le_pow_left₀ hhr.le hb 2
    have hcube := mul_le_mul_of_nonneg_right hrr (sq_nonneg (r:ℝ))
    nlinarith only [hsq,hcube,sq_nonneg (r:ℝ)]
  let k := h / (4*r)
  let β := h - (k+k)*r
  have hk₀ : 0 < k := Nat.div_pos (Nat.le_of_not_gt hSmall) (by positivity)
  have hkLow : k*(4*r) ≤ h := Nat.div_mul_le_self _ _
  have hkHigh : h < (k+1)*(4*r) := by
    have hh' := Nat.div_lt_iff_lt_mul (x := h) (y := k+1) (show 0 < 4*r by positivity)
    exact hh'.mp (show h/(4*r) < k+1 by exact Nat.lt_succ_self k)
  have hkr : (k+k)*r ≤ h := by nlinarith only [hkLow]
  have hβ : h ≤ 2*β := by
    have hh' : β + (k+k)*r = h := Nat.sub_add_cancel hkr
    nlinarith only [hh',hkLow]
  have hBudget : (k+k)*r+β ≤ h := by omega
  have hbound := hv k β hBudget
  have hkk : k*k ≤ 2*r := by
    apply Nat.le_of_not_gt
    intro hcontra
    have hm := Nat.mul_lt_mul_of_pos_right hcontra hh
    have hβ' := Nat.mul_le_mul_left (k*k) hβ
    nlinarith only [hm,hβ',hbound]
  have hUpper : h ≤ 8*r*k := by nlinarith only [hkHigh,Nat.mul_le_mul_right (4*r) (show 1 ≤ k from hk₀)]
  have hUpper' : (h:ℝ) ≤ 8*(r:ℝ)*(k:ℝ) := by exact_mod_cast hUpper
  have hkk' : (k:ℝ)^2 ≤ 2*(r:ℝ) := by rw [pow_two]; exact_mod_cast hkk
  have hs := pow_le_pow_left₀ hhr.le hUpper' 2
  have hs' := mul_le_mul_of_nonneg_left hkk' (sq_nonneg (r:ℝ))
  nlinarith only [hs,hs',mul_nonneg (sq_nonneg (r:ℝ)) hrr'.le]

/-- Spiro's eligible-coverage bound, with the stated constant. -/
theorem spiroEligible (D : Digraph V) [Nonempty V] :
    ∃ Q : Finset V, OutwardQuasiKernel D Q ∧
      (1/8 : ℝ) * ((eligibleVertices D).card:ℝ)^(2/3:ℝ) ≤
        (((closedOut D Q) ∩ eligibleVertices D).card : ℝ) := by
  classical
  obtain ⟨Q,hQ,hMax⟩ := exists_max_eligible_coverage D
  let r := ((closedOut D Q) ∩ eligibleVertices D).card
  let h := (eligibleVertices D).card
  have hr : 0 < r := by
    apply Finset.card_pos.mpr
    obtain ⟨x,hx⟩ := quasiKernel_nonempty D Q hQ
    exact ⟨x,Finset.mem_inter.mpr ⟨subset_closedOut D Q hx,subset_eligibleVertices D Q hQ hx⟩⟩
  have hh : 0 < h := hr.trans_le (Finset.card_le_card Finset.inter_subset_right)
  have hRefl : Liftable D (Function.Embedding.refl V) := by
    intro T hT
    exact ⟨T,hT,by simp⟩
  have hFull : remaining D (Function.Embedding.refl V) = eligibleVertices D := by
    simp [remaining]
  have hcount :=
    rectangle_numeric hh hr (fun k β hb => by
      obtain ⟨H,_,hLoad⟩ := load_rectangle D hMax k k β V (Function.Embedding.refl V) hRefl
        (by rw [hFull]; exact hb)
      exact hLoad.trans (load_at_most D hMax H))
  refine ⟨Q,hQ,?_⟩
  change (1/8:ℝ) * (h:ℝ)^(2/3:ℝ) ≤ (r:ℝ)
  rw [← cubeRoot_sq (Nat.cast_nonneg h)]
  apply (pow_le_pow_iff_left₀ (by positivity) (Nat.cast_nonneg r) (by decide : 3 ≠ 0)).mp
  rw [mul_pow,pow_right_comm (cubeRoot (h:ℝ)) 2 3,cubeRoot_cube (Nat.cast_nonneg h)]
  norm_num
  linarith only [hcount]

end QuasiKernelBounds.SpiroCounting
