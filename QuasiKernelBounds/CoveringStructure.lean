import QuasiKernelBounds.Transport

set_option autoImplicit false

namespace QuasiKernelBounds

open BorelGraphMission

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- All vertices that occur in at least one quasi-kernel. -/
noncomputable def eligibleVertices (D : Digraph V) : Finset V := by
  classical
  exact Finset.univ.filter (Eligible D)

@[simp] theorem mem_eligibleVertices (D : Digraph V) (x : V) :
    x ∈ eligibleVertices D ↔ Eligible D x := by
  classical
  simp [eligibleVertices]

theorem subset_eligibleVertices (D : Digraph V) (Q : Finset V) (hQ : OutwardQuasiKernel D Q) :
    Q ⊆ eligibleVertices D :=
  fun x hx => (mem_eligibleVertices _ _).2 ⟨Q,hQ,hx⟩

theorem quasiKernel_nonempty [Nonempty V] (D : Digraph V) (Q : Finset V)
    (hQ : OutwardQuasiKernel D Q) : Q.Nonempty := by
  obtain ⟨x⟩ := ‹Nonempty V›
  by_contra h
  have he : Q = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
  have he' : closedOut D (∅ : Finset V) = ∅ := by
    ext y
    simp [mem_closedOut]
  have hx := hQ.2 x
  rw [he,he',he'] at hx
  exact Finset.notMem_empty x hx

theorem exists_max_eligible_coverage (D : Digraph V) :
    ∃ Q : Finset V, OutwardQuasiKernel D Q ∧
      ∀ T : Finset V, OutwardQuasiKernel D T →
        ((closedOut D T) ∩ eligibleVertices D).card ≤ ((closedOut D Q) ∩ eligibleVertices D).card := by
  classical
  let candidates := (Finset.univ : Finset V).powerset.filter (OutwardQuasiKernel D)
  obtain ⟨T,hT⟩ := existsOutwardQuasiKernel D
  have hne : candidates.Nonempty := ⟨T, by simp [candidates,hT]⟩
  obtain ⟨Q,hQ,hMax⟩ := candidates.exists_max_image
    (fun Q => ((closedOut D Q) ∩ eligibleVertices D).card) hne
  exact ⟨Q,(Finset.mem_filter.mp hQ).2,fun R hR => hMax R (by simp [candidates,hR])⟩

theorem eligible_residual_subset (D : Digraph V) (I : Finset V) (hI : D.IsIndependent (I : Set V)) :
    (eligibleVertices (D.induce {x | x ∉ closedOut D I})).map
        (subtypeEmbedding (fun x => x ∉ closedOut D I)) ⊆
      eligibleVertices D \ closedOut D I := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨T,hT,hyT⟩ := (mem_eligibleVertices _ _).mp hy
  obtain ⟨Q,hQ,hTQ,_⟩ := liftQuasiKernel D I hI T hT
  exact Finset.mem_sdiff.mpr
    ⟨subset_eligibleVertices D Q hQ (hTQ (Finset.mem_map.mpr ⟨y,hyT,rfl⟩)), y.property⟩

theorem eligible_residual_card_le (D : Digraph V) (I : Finset V)
    (hI : D.IsIndependent (I : Set V)) :
    (eligibleVertices (D.induce {x | x ∉ closedOut D I})).card ≤
      (eligibleVertices D).card - ((closedOut D I) ∩ eligibleVertices D).card := by
  have h := Finset.card_le_card (eligible_residual_subset D I hI)
  rw [Finset.card_map] at h
  have hDiff : eligibleVertices D \ closedOut D I =
      eligibleVertices D \ (closedOut D I ∩ eligibleVertices D) := by
    ext x
    simp [Finset.mem_sdiff]
  rw [hDiff,Finset.card_sdiff_of_subset Finset.inter_subset_right] at h
  exact h

/-- Every member is a quasi-kernel, and their closed out-neighborhoods cover the graph. -/
def IsCoveringFamily (D : Digraph V) {k : ℕ} (Q : Fin k → Finset V) : Prop :=
  (∀ i, OutwardQuasiKernel D (Q i)) ∧ ∀ x : V, ∃ i, x ∈ closedOut D (Q i)

/-- Use a nonnegative monotone potential on eligible counts to bound the number of deletions. -/
theorem coveringFamily_of_potential_of_property (N : ℕ) (score : ℕ → ℝ)
    (hNonneg : ∀ m, 0 ≤ score m) (hMono : Monotone score)
    (P : ∀ {W : Type u}, Digraph W → Prop)
    (hInduce : ∀ (W : Type u) (E : Digraph W) (S : Set W), P E → P (E.induce S))
    (hChoose : ∀ (W : Type u) [Fintype W] [DecidableEq W], Fintype.card W ≤ N →
      Nonempty W → ∀ E : Digraph W, P E →
        ∃ Q : Finset W, OutwardQuasiKernel E Q ∧
          score ((eligibleVertices E).card - ((closedOut E Q) ∩ eligibleVertices E).card) + 1 ≤
            score (eligibleVertices E).card)
    (D : Digraph V) (hD : P D) (hV : Fintype.card V ≤ N) :
    ∃ (k : ℕ) (Q : Fin k → Finset V), (k : ℝ) ≤ score (eligibleVertices D).card ∧
      IsCoveringFamily D Q := by
  classical
  suffices h : ∀ n : ℕ, ∀ (W : Type u) [Fintype W] [DecidableEq W],
      Fintype.card W = n → n ≤ N → ∀ E : Digraph W, P E →
        ∃ (k : ℕ) (Q : Fin k → Finset W), (k : ℝ) ≤ score (eligibleVertices E).card ∧
          IsCoveringFamily E Q from h _ V rfl hV D hD
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ _ hW hn E hE
    by_cases hNe : Nonempty W
    · letI : Nonempty W := hNe
      obtain ⟨Q,hQ,hDrop⟩ := hChoose W (hW ▸ hn) hNe E hE
      let R : Set W := {x | x ∉ closedOut E Q}
      have hR : Fintype.card R < n := by
        change Fintype.card {x : W // x ∉ closedOut E Q} < n
        rw [complement_closedOut_card, ← hW]
        apply (Finset.card_compl_lt_iff_nonempty _).mpr
        exact (quasiKernel_nonempty E Q hQ).mono (subset_closedOut E Q)
      have hProp : P (E.induce R) := hInduce W E R hE
      obtain ⟨k,T,hk,hT,hCover⟩ := ih _ hR R rfl (hR.le.trans hn) (E.induce R) hProp
      have hLift (i : Fin k) : ∃ P : Finset W, OutwardQuasiKernel E P ∧
          (closedOut (E.induce R) (T i)).map (subtypeEmbedding (· ∈ R)) ⊆ closedOut E P := by
        obtain ⟨P,hP,hTP,_⟩ := liftQuasiKernel E Q hQ.1 (T i) (hT i)
        exact ⟨P,hP,(closedOut_induce_map E R (T i)).trans (closedOut_mono E hTP)⟩
      choose P hP hCP using hLift
      refine ⟨k+1,Fin.cases Q P,?_ ,?_ ,?_⟩
      · have hle := hMono (eligible_residual_card_le E Q hQ.1)
        push_cast
        linarith only [hk,hDrop,hle]
      · intro i
        exact Fin.cases hQ hP i
      · intro x
        by_cases hx : x ∈ closedOut E Q
        · exact ⟨0,hx⟩
        · let y : R := ⟨x,hx⟩
          obtain ⟨i,hi⟩ := hCover y
          exact ⟨i.succ,hCP i (Finset.mem_map.mpr ⟨y,hi,rfl⟩)⟩
    · letI : IsEmpty W := not_nonempty_iff.mp hNe
      exact ⟨0,Fin.elim0,by simpa using hNonneg (eligibleVertices E).card,
        fun i => i.elim0, isEmptyElim⟩

/-- Use an eligible-coverage potential on oriented graphs. -/
theorem coveringFamily_of_potential (N : ℕ) (score : ℕ → ℝ)
    (hNonneg : ∀ m, 0 ≤ score m) (hMono : Monotone score)
    (hChoose : ∀ (W : Type u) [Fintype W] [DecidableEq W], Fintype.card W ≤ N →
      Nonempty W → ∀ E : Digraph W, IsOriented E →
        ∃ Q : Finset W, OutwardQuasiKernel E Q ∧
          score ((eligibleVertices E).card - ((closedOut E Q) ∩ eligibleVertices E).card) + 1 ≤
            score (eligibleVertices E).card)
    (D : Digraph V) (hD : IsOriented D) (hV : Fintype.card V ≤ N) :
    ∃ (k : ℕ) (Q : Fin k → Finset V), (k : ℝ) ≤ score (eligibleVertices D).card ∧
      IsCoveringFamily D Q :=
  coveringFamily_of_potential_of_property N score hNonneg hMono (fun E => IsOriented E)
    (fun _ _ _ hE {x y} => hE (x := x.val) (y := y.val)) hChoose D hD hV

end QuasiKernelBounds