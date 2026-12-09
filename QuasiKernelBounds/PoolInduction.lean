import QuasiKernelBounds.KernelBasics

set_option autoImplicit false

namespace QuasiKernelBounds

open BorelGraphMission

universe u

/-- Count of vertices in the pool covered by a kernel in at most one step. -/
noncomputable def poolCoverage {V : Type u} [Fintype V] [DecidableEq V] (D : Digraph V)
    (X Q : Finset V) : ℕ :=
  ((closedOut D Q) ∩ X).card

/-- A strictly less-than-threshold pool cannot be minimal if the kernels are too large. -/
theorem poolBound_of_small_kernels {a : ℝ} (ha : 0 < a) (b : ℕ)
    (ruleOut : ∀ (V : Type u) [Fintype V] [DecidableEq V] (D : Digraph V),
      IsOriented D → ∀ X : Finset V,
      (∀ x, Eligible D x → x ∈ X) →
      (∀ x ∈ X, (outNeighborsWithin D X x).card ≤ b) →
      1 < a ^ 2 * (X.card : ℝ) →
      (∀ Q, OutwardQuasiKernel D Q → (poolCoverage D X Q : ℝ) < a * X.card) →
      (∀ Q, OutwardQuasiKernel D Q → (Q.card : ℝ) < a ^ 2 * X.card) → False) :
    ∀ (V : Type u) [Fintype V] [DecidableEq V] (D : Digraph V),
      IsOriented D → ∀ X : Finset V,
      (∀ x, Eligible D x → x ∈ X) →
      (∀ x ∈ X, (outNeighborsWithin D X x).card ≤ b) →
      ∃ Q, OutwardQuasiKernel D Q ∧ a * X.card ≤ (poolCoverage D X Q : ℝ) := by
  classical
  suffices h : ∀ n : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V] (D : Digraph V),
      IsOriented D → ∀ X : Finset V,
      X.card = n →
      (∀ x, Eligible D x → x ∈ X) →
      (∀ x ∈ X, (outNeighborsWithin D X x).card ≤ b) →
      ∃ Q, OutwardQuasiKernel D Q ∧ a * X.card ≤ (poolCoverage D X Q : ℝ) from
    fun V _ _ D hD X hX hBound => h _ V D hD X rfl hX hBound
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ D hD X hXCard hX hBound
    by_contra! hw
    have hXne : X.Nonempty := by
      by_contra h
      have hempty : X = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      obtain ⟨Q,hQ⟩ := existsOutwardQuasiKernel D
      simpa [hempty, poolCoverage] using hw Q hQ
    have hQsub (Q : Finset V) (hQ : OutwardQuasiKernel D Q) : Q ⊆ X :=
      fun x hx => hX x ⟨Q,hQ,hx⟩
    have hQne (Q : Finset V) (hQ : OutwardQuasiKernel D Q) : Q.Nonempty := by
      by_contra h
      have hempty : Q = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      obtain ⟨x,hx⟩ := hXne
      simpa only [hempty, mem_closedOut, Finset.notMem_empty, false_or, false_and,
        exists_false] using hQ.2 x
    have hSmall (Q : Finset V) (hQ : OutwardQuasiKernel D Q) :
        (Q.card : ℝ) < a ^ 2 * X.card := by
      let P : Set V := {x | x ∉ closedOut D Q}
      let emb := subtypeEmbedding (· ∈ P)
      let X' : Finset P := X.subtype (· ∈ P)
      let D' := D.induce P
      have hD' : IsOriented D' := fun _ _ h => hD h
      have hSmaller : X'.card < n := by
        obtain ⟨q,hq⟩ := hQne Q hQ
        have hs : (X.filter (· ∈ P)) ⊂ X := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.filter_subset _ _, ?_⟩
          intro hEq
          have hm : q ∈ X.filter (· ∈ P) := hEq.symm ▸ hQsub Q hQ hq
          exact (Finset.mem_filter.mp hm).2 (subset_closedOut _ _ hq)
        rw [← hXCard, Finset.card_subtype]
        exact Finset.card_lt_card hs
      have hIn (v : P) (hv : v ∈ X') : v.val ∈ X :=
        Finset.mem_subtype.mp hv
      have hX' : ∀ x, Eligible D' x → x ∈ X' := by
        rintro v ⟨T,hT,hv⟩
        obtain ⟨R,hR,hRT,_⟩ := liftQuasiKernel D Q hQ.1 T hT
        apply Finset.mem_subtype.mpr
        exact hX _ ⟨R,hR,hRT (Finset.mem_map.mpr ⟨v,hv,rfl⟩)⟩
      have hBound' : ∀ x ∈ X', (outNeighborsWithin D' X' x).card ≤ b := by
        intro x hx
        calc
          (outNeighborsWithin D' X' x).card =
              ((outNeighborsWithin D' X' x).map emb).card := (Finset.card_map _).symm
          _ ≤ (outNeighborsWithin D X x.val).card := by
            apply Finset.card_le_card
            intro y hy
            obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hy
            have hv' : v ∈ X' ∧ D'.Arc x v := by simpa [outNeighborsWithin] using hv
            exact Finset.mem_filter.mpr ⟨hIn _ hv'.1, hv'.2⟩
          _ ≤ b := hBound _ (hIn _ hx)
      obtain ⟨T,hT,hTC⟩ := ih _ hSmaller P D' hD' X' rfl hX' hBound'
      obtain ⟨R,hR,hRT,hRQ⟩ := liftQuasiKernel D Q hQ.1 T hT
      let A := ((closedOut D' T) ∩ X').map emb
      have hAR : A ⊆ closedOut D R ∩ X := by
        intro y hy
        obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hy
        have hClose := closedOut_induce_map D P T (Finset.mem_map.mpr
          ⟨v,(Finset.mem_inter.mp hv).1,rfl⟩)
        exact Finset.mem_inter.mpr ⟨closedOut_mono D hRT hClose,
          hIn _ (Finset.mem_inter.mp hv).2⟩
      have hRA : Disjoint Q A := by
        rw [Finset.disjoint_left]
        intro y hy hyA
        obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hyA
        exact v.property (subset_closedOut _ _ hy)
      have hCard : Q.card + A.card ≤ poolCoverage D X R := by
        rw [← Finset.card_union_of_disjoint hRA]
        apply Finset.card_le_card
        exact Finset.union_subset (fun y hy => Finset.mem_inter.mpr ⟨hRQ hy,hQsub Q hQ hy⟩)
          hAR
      have hACard : A.card = poolCoverage D' X' T := Finset.card_map _
      have hSplit : X'.card + poolCoverage D X Q = X.card := by
        have hMap : X'.map emb = X \ closedOut D Q := by
          ext y
          constructor
          · intro h
            obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp h
            exact Finset.mem_sdiff.mpr ⟨hIn _ hv, v.property⟩
          · intro h
            obtain ⟨hy, hyQ⟩ := Finset.mem_sdiff.mp h
            exact Finset.mem_map.mpr ⟨⟨y,hyQ⟩,Finset.mem_subtype.mpr hy,rfl⟩
        rw [← Finset.card_map emb, hMap, poolCoverage, Finset.inter_comm (closedOut D Q) X, Finset.card_sdiff_add_card_inter]
      have hCard' : (Q.card : ℝ) + (A.card : ℝ) ≤ (poolCoverage D X R : ℝ) := by
        exact_mod_cast hCard
      have hSplit' : (X'.card : ℝ) + (poolCoverage D X Q : ℝ) = (X.card : ℝ) := by
        exact_mod_cast hSplit
      have hFirst : (Q.card : ℝ) < a * (poolCoverage D X Q : ℝ) := by
        have hh := hw R hR
        rw [hACard] at hCard'
        nlinarith [congrArg (fun t : ℝ => a*t) hSplit']
      calc
        _ < a * (poolCoverage D X Q : ℝ) := hFirst
        _ < a ^ 2 * X.card := by
          have hh := mul_lt_mul_of_pos_left (hw Q hQ) ha
          simpa only [pow_two, mul_assoc] using hh
    obtain ⟨Q,hQ⟩ := existsOutwardQuasiKernel D
    have hQPos : (1 : ℝ) ≤ Q.card := by exact_mod_cast Finset.card_pos.mpr (hQne Q hQ)
    exact ruleOut V D hD X hX hBound (hQPos.trans_lt (hSmall Q hQ)) hw hSmall

end QuasiKernelBounds
