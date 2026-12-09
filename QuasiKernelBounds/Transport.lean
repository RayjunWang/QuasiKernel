import QuasiKernelBounds.KernelBasics

set_option autoImplicit false

namespace QuasiKernelBounds

open BorelGraphMission

universe u v

variable {V : Type u} {W : Type v}

/-- Transport a digraph along a bijection of its vertices. -/
def relabel (e : W ≃ V) (D : Digraph V) : Digraph W where
  Arc x y := D.Arc (e x) (e y)
  loopless x := D.loopless (e x)

@[simp] theorem relabel_arc (e : W ≃ V) (D : Digraph V) (x y : W) :
    (relabel e D).Arc x y ↔ D.Arc (e x) (e y) := Iff.rfl

theorem relabel_oriented_iff (e : W ≃ V) (D : Digraph V) :
    IsOriented (relabel e D) ↔ IsOriented D := by
  constructor
  · intro h x y hxy hyx
    exact h (x := e.symm x) (y := e.symm y) (by simpa) (by simpa)
  · intro h x y hxy
    exact h hxy

theorem relabel_sourceFree_iff (e : W ≃ V) (D : Digraph V) :
    SourceFree (relabel e D) ↔ SourceFree D := by
  constructor
  · intro h y
    obtain ⟨x,hx⟩ := h (e.symm y)
    exact ⟨e x,by simpa using hx⟩
  · intro h y
    obtain ⟨x,hx⟩ := h (e y)
    exact ⟨e.symm x,by simpa using hx⟩

@[simp] theorem mem_map_relabel (e : W ≃ V) (S : Finset W) (x : W) :
    e x ∈ S.map e.toEmbedding ↔ x ∈ S := by
  simp [Finset.mem_map_equiv]

variable [Fintype V] [Fintype W]

theorem closedOut_map_relabel (e : W ≃ V) (D : Digraph V) (S : Finset W) :
    (closedOut (relabel e D) S).map e.toEmbedding = closedOut D (S.map e.toEmbedding) := by
  ext y
  obtain ⟨y, rfl⟩ := e.surjective y
  simp only [mem_map_relabel, mem_closedOut, relabel_arc]
  refine or_congr Iff.rfl ⟨?_,?_⟩
  · rintro ⟨x,hx,hxy⟩
    exact ⟨e x, (mem_map_relabel e _ _).mpr hx, hxy⟩
  · rintro ⟨x,hx,hxy⟩
    exact ⟨e.symm x, (mem_map_relabel e _ _).mp (by simpa using hx), by simpa using hxy⟩

theorem quasiKernel_relabel_iff (e : W ≃ V) (D : Digraph V) (Q : Finset W) :
    OutwardQuasiKernel (relabel e D) Q ↔ OutwardQuasiKernel D (Q.map e.toEmbedding) := by
  have hmem (y : W) :
      e y ∈ closedOut D (closedOut D (Q.map e.toEmbedding)) ↔
        y ∈ closedOut (relabel e D) (closedOut (relabel e D) Q) := by
    rw [← closedOut_map_relabel, ← closedOut_map_relabel, mem_map_relabel]
  constructor
  · intro h
    refine ⟨?_,fun y => ?_⟩
    · intro x y hx hy hxy
      obtain ⟨x,rfl⟩ := e.surjective x
      obtain ⟨y,rfl⟩ := e.surjective y
      exact h.1 ((mem_map_relabel e Q x).mp hx) ((mem_map_relabel e Q y).mp hy) hxy
    · obtain ⟨y,rfl⟩ := e.surjective y
      exact (hmem y).mpr (h.2 y)
  · intro h
    refine ⟨?_,fun y => (hmem y).mp (h.2 (e y))⟩
    intro x y hx hy hxy
    exact h.1 ((mem_map_relabel e Q x).mpr hx) ((mem_map_relabel e Q y).mpr hy) hxy

theorem eligible_relabel_iff (e : W ≃ V) (D : Digraph V) (x : W) :
    Eligible (relabel e D) x ↔ Eligible D (e x) := by
  constructor
  · rintro ⟨Q,hQ,hx⟩
    exact ⟨Q.map e.toEmbedding, (quasiKernel_relabel_iff e D Q).mp hQ,
      (mem_map_relabel _ _ _).mpr hx⟩
  · rintro ⟨Q,hQ,hx⟩
    let R := Q.map e.symm.toEmbedding
    have hmap : R.map e.toEmbedding = Q := by
      ext y
      obtain ⟨y,rfl⟩ := e.surjective y
      simp [R, Finset.mem_map_equiv]
    refine ⟨R,(quasiKernel_relabel_iff e D R).mpr (hmap.symm ▸ hQ),?_⟩
    exact (mem_map_relabel e R x).mp (hmap.symm ▸ hx)

theorem outNeighborsWithin_map_relabel (e : W ≃ V) (D : Digraph V) (S : Finset W) (x : W) :
    (outNeighborsWithin (relabel e D) S x).map e.toEmbedding =
      outNeighborsWithin D (S.map e.toEmbedding) (e x) := by
  classical
  ext y
  obtain ⟨y,rfl⟩ := e.surjective y
  simp [outNeighborsWithin]

/-- Keep one direction of each opposite pair, preserving undirected adjacency. -/
noncomputable def orient (D : Digraph V) : Digraph V where
  Arc x y := D.Arc x y ∧ (¬ D.Arc y x ∨ Fintype.equivFin V x < Fintype.equivFin V y)
  loopless x h := D.loopless x h.1

theorem orient_oriented (D : Digraph V) : IsOriented (orient D) := by
  intro x y hx hy
  exact (hx.2.resolve_left (fun hn => hn hy.1)).not_gt (hy.2.resolve_left (fun hn => hn hx.1))

theorem orient_adj (D : Digraph V) (x y : V) : (orient D).Adj x y ↔ D.Adj x y := by
  constructor
  · rintro (h | h)
    · exact Or.inl h.1
    · exact Or.inr h.1
  · intro h
    by_cases hx : D.Arc x y
    · by_cases hy : D.Arc y x
      · have hne : Fintype.equivFin V x ≠ Fintype.equivFin V y :=
          fun he => D.loopless x ((Fintype.equivFin V).injective he ▸ hx)
        exact (lt_or_gt_of_ne hne).imp (fun h => ⟨hx,Or.inr h⟩) (fun h => ⟨hy,Or.inr h⟩)
      · exact Or.inl ⟨hx,Or.inl hy⟩
    · exact Or.inr ⟨h.resolve_left hx,Or.inl hx⟩

theorem closeOut_orient_subset (D : Digraph V) (S : Finset V) :
    closedOut (orient D) S ⊆ closedOut D S := by
  intro y hy
  rw [mem_closedOut] at hy ⊢
  exact hy.imp id (fun ⟨x,hx,hxy⟩ => ⟨x,hx,hxy.1⟩)

theorem quasiKernel_of_orient (D : Digraph V) (Q : Finset V)
    (hQ : OutwardQuasiKernel (orient D) Q) : OutwardQuasiKernel D Q := by
  refine ⟨?_,fun y => closedOut_mono D (closeOut_orient_subset D Q)
    (closeOut_orient_subset D _ (hQ.2 y))⟩
  intro x y hx hy hxy
  rcases (orient_adj D x y).mpr (Or.inl hxy) with h | h
  · exact hQ.1 hx hy h
  · exact hQ.1 hy hx h

end QuasiKernelBounds
