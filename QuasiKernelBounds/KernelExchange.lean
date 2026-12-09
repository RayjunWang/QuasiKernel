import QuasiKernelBounds.KernelBasics

set_option autoImplicit false

namespace QuasiKernelBounds

open BorelGraphMission
open scoped BigOperators

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- A minimum quasi-kernel exists in a finite digraph. -/
theorem exists_minimum_quasiKernel (D : Digraph V) :
    ∃ Q : Finset V, OutwardQuasiKernel D Q ∧
      ∀ T : Finset V, OutwardQuasiKernel D T → Q.card ≤ T.card := by
  classical
  let candidates := (Finset.univ : Finset V).powerset.filter (OutwardQuasiKernel D)
  obtain ⟨T,hT⟩ := existsOutwardQuasiKernel D
  have hne : candidates.Nonempty := ⟨T, by simp [candidates,hT]⟩
  obtain ⟨Q,hQ,hMin⟩ := candidates.exists_min_image Finset.card hne
  exact ⟨Q,(Finset.mem_filter.mp hQ).2,fun R hR => hMin R (by simp [candidates,hR])⟩

private theorem twice_mono (D : Digraph V) {P Q : Finset V} (hPQ : P ⊆ Q) :
    closedOut D (closedOut D P) ⊆ closedOut D (closedOut D Q) :=
  closedOut_mono D (closedOut_mono D hPQ)

/-- Compare the cardinality of a smallest quasi-kernel with a covering family
on the induced subgraph of vertices at distance two. -/
theorem minimumKernel_exchange (D : Digraph V) (hSource : SourceFree D)
    (Q : Finset V) (hQ : OutwardQuasiKernel D Q)
    (hMin : ∀ T : Finset V, OutwardQuasiKernel D T → Q.card ≤ T.card)
    (t : ℕ) (T : Fin t → Finset {x : V // x ∉ closedOut D Q})
    (hT : ∀ i, OutwardQuasiKernel (D.induce {x | x ∉ closedOut D Q}) (T i))
    (hCover : ∀ x : {x : V // x ∉ closedOut D Q},
      ∃ i, x ∈ closedOut (D.induce {x | x ∉ closedOut D Q}) (T i)) :
    Fintype.card V ≤ 2 * (Fintype.card V - Q.card) + (Fintype.card V - Q.card) * t := by
  classical
  let A := closedOut D Q \ Q
  let F : Set V := {x | x ∉ closedOut D Q}
  let e := subtypeEmbedding (· ∈ F)
  let j := Fintype.card V - Q.card
  have hPredA (x : A) : ∃ q ∈ Q, D.Arc q x.val := by
    rcases (mem_closedOut _ _ _).mp (Finset.mem_sdiff.mp x.property).1 with h | h
    · exact ((Finset.mem_sdiff.mp x.property).2 h).elim
    · exact h
  choose pred hPredQ hPredArc using hPredA
  let Q₁ : Finset V := Finset.univ.image pred
  let Q₂ := Q \ Q₁
  have hQ₁Q : Q₁ ⊆ Q := by
    intro q hq
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hq
    exact hPredQ x
  have hAcard : A.card ≤ j := by
    exact Finset.card_le_card (t := Finset.univ \ Q) (fun _ hx =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(Finset.mem_sdiff.mp hx).2⟩) |>.trans
        (by simp [j,Finset.card_sdiff_of_subset])
  have hQ₁card : Q₁.card ≤ j := calc
    _ ≤ Fintype.card A := Finset.card_image_le.trans_eq Finset.card_univ
    _ ≤ _ := by simpa only [Fintype.card_coe] using hAcard
  have hPart : Q₂.card + Q₁.card = Q.card := Finset.card_sdiff_add_card_eq_card hQ₁Q
  have hCoverA : A ⊆ closedOut D Q₁ := by
    intro x hx
    let a : A := ⟨x,hx⟩
    exact (mem_closedOut _ _ _).mpr
      (Or.inr ⟨pred a, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩, hPredArc a⟩)
  have hQFar {q x : V} (hq : q ∈ Q) (hx : x ∈ F) : ¬ D.Arc q x :=
    fun h => hx ((mem_closedOut _ _ _).mpr (Or.inr ⟨q,hq,h⟩))
  have hOutside (x : V) (hx : x ∉ Q) : x ∈ closedOut D (closedOut D Q₁) := by
    by_cases h : x ∈ closedOut D Q
    · exact subset_closedOut _ _ (hCoverA (Finset.mem_sdiff.mpr ⟨h,hx⟩))
    · rcases (mem_closedOut _ _ _).mp (hQ.2 x) with hx' | ⟨y,hy,hyx⟩
      · exact (h hx').elim
      · have hyn : y ∉ Q := fun hyQ => hQFar hyQ h hyx
        exact (mem_closedOut _ _ _).mpr (Or.inr ⟨y,
          hCoverA (Finset.mem_sdiff.mpr ⟨hy,hyn⟩), hyx⟩)
  have hPredFar (q : V) (hq : q ∈ Q₂) : ∃ x ∈ F, D.Arc x q := by
    obtain ⟨x,hxq⟩ := hSource q
    have hq' := (Finset.mem_sdiff.mp hq).1
    have hx : x ∉ Q := fun h => hQ.1 h hq' hxq
    refine ⟨x,?_ ,hxq⟩
    intro hxC
    let Q' := Q.erase q
    have hSub : Q₁ ⊆ Q' := by
      intro y hy
      exact Finset.mem_erase.mpr
        ⟨fun h => (Finset.mem_sdiff.mp hq).2 (h ▸ hy),hQ₁Q hy⟩
    have hNew : OutwardQuasiKernel D Q' := by
      refine ⟨fun _ _ hy hz h => hQ.1 (Finset.mem_of_mem_erase hy) (Finset.mem_of_mem_erase hz) h,
        fun y => ?_⟩
      by_cases hy : y ∈ Q
      · by_cases h : y = q
        · subst y
          exact (mem_closedOut _ _ _).mpr (Or.inr ⟨x,
            closedOut_mono D hSub (hCoverA (Finset.mem_sdiff.mpr ⟨hxC,hx⟩)),hxq⟩)
        · exact subset_closedOut _ _ (subset_closedOut _ _ (Finset.mem_erase.mpr ⟨h,hy⟩))
      · exact twice_mono D hSub (hOutside y hy)
    exact (not_lt_of_ge (hMin Q' hNew)) (Finset.card_erase_lt_of_mem hq')
  let R (i : Fin t) := (T i).map e
  let C (i : Fin t) := Q₂ ∩ closedOut D (closedOut D (R i))
  have hC (i : Fin t) : (C i).card ≤ (T i).card := by
    let R' := R i
    let C' := C i
    let S := R' ∪ ((Q₂ \ C') ∪ (Q₁ \ closedOut D R'))
    have hRsub : R' ⊆ S := Finset.subset_union_left
    have hQR : (Q₂ \ C') ∪ (Q₁ \ closedOut D R') ⊆ Q := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).1
      · exact hQ₁Q (Finset.mem_sdiff.mp hx).1
    have hI : D.IsIndependent (S : Set V) := by
      intro x y hx hy hxy
      change x ∈ S at hx
      change y ∈ S at hy
      rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
      · obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hy
        exact (hT i).1 ha hb hxy
      · have hOne := (mem_closedOut D R' y).mpr (Or.inr ⟨x,hx,hxy⟩)
        rcases Finset.mem_union.mp hy with hy | hy
        · exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_inter.mpr
            ⟨(Finset.mem_sdiff.mp hy).1,subset_closedOut _ _ hOne⟩)
        · exact (Finset.mem_sdiff.mp hy).2 hOne
      · obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp hy
        exact hQFar (hQR hx) b.property hxy
      · exact hQ.1 (hQR hx) (hQR hy) hxy
    have hQ₁Cover : Q₁ ⊆ closedOut D S := by
      intro x hx
      by_cases h : x ∈ closedOut D R'
      · exact closedOut_mono D hRsub h
      · exact subset_closedOut _ _ (Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx,h⟩)))
    have hReach : ∀ y : V, y ∈ closedOut D (closedOut D S) := by
      intro y
      by_cases hF : y ∈ F
      · let z : F := ⟨y,hF⟩
        have hz := (hT i).2 z
        have h1 := closedOut_induce_map D F (closedOut (D.induce F) (T i))
          (Finset.mem_map.mpr ⟨z,hz,rfl⟩)
        have h2 := closedOut_induce_map D F (T i)
        exact closedOut_mono D (h2.trans (closedOut_mono D hRsub)) h1
      · by_cases hQy : y ∈ Q
        · by_cases hQ₁y : y ∈ Q₁
          · exact subset_closedOut _ _ (hQ₁Cover hQ₁y)
          · have h2 : y ∈ Q₂ := Finset.mem_sdiff.mpr ⟨hQy,hQ₁y⟩
            by_cases hCy : y ∈ C'
            · exact twice_mono D hRsub (Finset.mem_inter.mp hCy).2
            · exact subset_closedOut _ _ (subset_closedOut _ _
                (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h2,hCy⟩))))
        · have hyC : y ∈ closedOut D Q := not_not.mp hF
          exact closedOut_mono D hQ₁Cover (hCoverA (Finset.mem_sdiff.mpr ⟨hyC,hQy⟩))
    have hCount : S.card ≤ (T i).card + ((Q₂.card - C'.card) + Q₁.card) := by
      refine (Finset.card_union_le _ _).trans ?_
      have hClose := Finset.card_union_le (Q₂ \ C') (Q₁ \ closedOut D R')
      have hSdiff : (Q₂ \ C').card = Q₂.card - C'.card :=
        Finset.card_sdiff_of_subset Finset.inter_subset_left
      have hLe : (Q₁ \ closedOut D R').card ≤ Q₁.card := Finset.card_le_card Finset.sdiff_subset
      change R'.card + ((Q₂ \ C') ∪ (Q₁ \ closedOut D R')).card ≤ _
      have hR' : R'.card = (T i).card := Finset.card_map _
      rw [hR']
      exact Nat.add_le_add_left
        ((hClose.trans (Nat.add_le_add_left hLe _)).trans_eq (by rw [hSdiff])) _
    have hMin' := hMin S ⟨hI,hReach⟩
    have hSub : C'.card ≤ Q₂.card := Finset.card_le_card Finset.inter_subset_left
    change C'.card ≤ (T i).card
    have hJoin := hMin'.trans hCount
    omega
  have hCover₂ : Q₂ ⊆ Finset.univ.biUnion C := by
    intro q hq
    obtain ⟨x,hx,hxq⟩ := hPredFar q hq
    obtain ⟨i,hi⟩ := hCover ⟨x,hx⟩
    have hx' : x ∈ closedOut D (R i) :=
      closedOut_induce_map D F (T i) (Finset.mem_map.mpr ⟨⟨x,hx⟩,hi,rfl⟩)
    have hq' := (mem_closedOut _ _ _).mpr (Or.inr ⟨x,hx',hxq⟩)
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_inter.mpr ⟨hq,hq'⟩⟩
  have hFcard : Fintype.card F ≤ j := by
    change Fintype.card {x : V // x ∉ closedOut D Q} ≤ j
    rw [complement_closedOut_card, Finset.card_compl]
    exact Nat.sub_le_sub_left (Finset.card_le_card (subset_closedOut D Q)) _
  have hQ₂card : Q₂.card ≤ j * t := by
    calc
      _ ≤ (Finset.univ.biUnion C).card := Finset.card_le_card hCover₂
      _ ≤ ∑ i, (C i).card := Finset.card_biUnion_le
      _ ≤ ∑ i, (T i).card := Finset.sum_le_sum fun i _ => hC i
      _ ≤ ∑ _i : Fin t, j :=
        Finset.sum_le_sum fun i _ => (Finset.card_le_univ (T i)).trans hFcard
      _ = _ := by simp [Nat.mul_comm]
  have hUpper : Q.card ≤ Fintype.card V := Finset.card_le_univ Q
  dsimp [j] at hQ₁card hQ₂card
  omega

theorem omitted_pos_of_sourceFree (D : Digraph V) [Nonempty V]
    (hSource : SourceFree D) (Q : Finset V) (hQ : OutwardQuasiKernel D Q) :
    0 < Fintype.card V - Q.card := by
  apply Nat.sub_pos_of_lt
  apply (Finset.card_lt_iff_ne_univ Q).mpr
  intro hU
  obtain ⟨x⟩ := ‹Nonempty V›
  obtain ⟨y,hyx⟩ := hSource x
  rw [hU] at hQ
  exact hQ.1 (Finset.mem_univ y) (Finset.mem_univ x) hyx

end QuasiKernelBounds
