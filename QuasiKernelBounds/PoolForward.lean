import QuasiKernelBounds.PoolGraph
import QuasiKernelBounds.Transport

set_option autoImplicit false

namespace QuasiKernelBounds

open BorelGraphMission

universe u v

variable {V : Type u} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem meanDegree_eq_two_arcs (D : Digraph V) (hD : IsOriented D) :
    meanUnderlyingDegree D = 2 * ((poolArcs D Finset.univ).card : ℝ) / Fintype.card V := by
  classical
  let A := poolArcs D Finset.univ
  let swap := Equiv.prodComm V V
  let B := A.map swap.toEmbedding
  have hB (xy : V × V) : xy ∈ B ↔ D.Arc xy.2 xy.1 := by
    simp [B, swap, A, Finset.mem_map_equiv]
  have hdisj : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro xy hxy hxy'
    exact hD ((mem_poolArcs D Finset.univ xy).mp hxy).2 ((hB xy).mp hxy')
  have hUnion : (Finset.univ.filter fun xy : V × V => D.Adj xy.1 xy.2) = A ∪ B := by
    ext xy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Digraph.Adj, Finset.mem_union,
      hB, A, mem_poolArcs]
  unfold meanUnderlyingDegree
  simp only [hUnion]
  change ((A ∪ B).card : ℝ) / Fintype.card V = _
  rw [Finset.card_union_of_disjoint hdisj]
  simp [B, A, two_mul]

omit [Fintype V] [DecidableEq V] in
theorem poolArcs_map_induce (D : Digraph V) (Y : Finset V) :
    (poolArcs (D.induce (Y : Set V)) Finset.univ).card = (poolArcs D Y).card := by
  classical
  let emb := subtypeEmbedding (· ∈ Y)
  have he : (poolArcs (D.induce (Y : Set V)) Finset.univ).map (emb.prodMap emb) =
      poolArcs D Y := by
    ext ⟨x,y⟩
    constructor
    · intro h
      obtain ⟨⟨x',y'⟩,hmem,he⟩ := Finset.mem_map.mp h
      have hx : (x'.val : V) = x := congrArg Prod.fst he
      have hy : (y'.val : V) = y := congrArg Prod.snd he
      subst x
      subst y
      exact (mem_poolArcs D Y _).mpr
        ⟨⟨x'.property,y'.property⟩, ((mem_poolArcs _ _ _).mp hmem).2⟩
    · intro h
      obtain ⟨⟨hx,hy⟩,ha⟩ := (mem_poolArcs D Y (x,y)).mp h
      exact Finset.mem_map.mpr ⟨(⟨x,hx⟩,⟨y,hy⟩), (mem_poolArcs _ _ _).mpr
        ⟨⟨Finset.mem_univ _, Finset.mem_univ _⟩,ha⟩,rfl⟩
  simpa using congrArg Finset.card he

omit [DecidableEq V] in
theorem poolArcs_card_relabel {W : Type v} [Fintype W] (e : W ≃ V) (D : Digraph V) :
    (poolArcs (relabel e D) Finset.univ).card = (poolArcs D Finset.univ).card := by
  classical
  let prodEquiv := e.prodCongr e
  have hMap : (poolArcs (relabel e D) Finset.univ).map prodEquiv.toEmbedding =
      poolArcs D Finset.univ := by
    ext xy
    obtain ⟨⟨x,y⟩,rfl⟩ := prodEquiv.surjective xy
    simp [Finset.mem_map_equiv, prodEquiv]
  simpa using congrArg Finset.card hMap

/-- The portion of the forward-set theorem used in the pool argument. -/
def PoolForwardBound (c d₀ : ℝ) : Prop :=
  ∀ (n k : ℕ) (D : Digraph (Fin n)) (label : Fin n → Fin k),
    0 < n → IsOriented D → ProperLabeling D label → Function.Surjective label →
    ∀ b : ℝ, d₀ ≤ b → meanUnderlyingDegree D ≤ b →
      ∃ S : Finset (Fin n), InducedAcyclic D S ∧
        c * (n : ℝ) * (iterLogFactor b : ℝ) / b ≤ (S.card : ℝ)

omit [Fintype V] [DecidableEq V] in
theorem acyclic_subset_of_poolForward {c d₀ b : ℝ} (hf : PoolForwardBound c d₀)
    (D : Digraph V) (hD : IsOriented D) (Y : Finset V) (hY : Y.Nonempty)
    (hb₀ : d₀ ≤ b) (hb : 2 * ((poolArcs D Y).card : ℝ) / Y.card ≤ b) :
    ∃ S : Finset V, S ⊆ Y ∧ InducedAcyclic D S ∧
      c * (Y.card : ℝ) * (iterLogFactor b : ℝ) / b ≤ (S.card : ℝ) := by
  classical
  let n := Fintype.card Y
  let e : Fin n ≃ Y := (Fintype.equivFin Y).symm
  let E := relabel e (D.induce (Y : Set V))
  have hCard : n = Y.card := Fintype.card_coe _
  have hE : IsOriented E := (relabel_oriented_iff _ _).mpr (fun _ _ ha => hD ha)
  have hdeg : meanUnderlyingDegree E ≤ b := by
    rw [meanDegree_eq_two_arcs E hE, poolArcs_card_relabel e,
      poolArcs_map_induce, Fintype.card_fin, hCard]
    exact hb
  have hLabel : ProperLabeling E id := by
    intro x y hxy he
    change x = y at he
    rw [← he] at hxy
    exact E.loopless x hxy
  obtain ⟨S,hS,hSize⟩ := hf n n E id (hCard.symm ▸ Finset.card_pos.mpr hY) hE hLabel
    Function.surjective_id b hb₀ hdeg
  let emb := e.toEmbedding.trans (subtypeEmbedding (· ∈ Y))
  obtain ⟨rank,hRank⟩ := hS
  have hSubset : S.map emb ⊆ Y := by
    rintro x hx
    obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hx
    exact (e u).property
  refine ⟨S.map emb,hSubset,⟨fun x => if hx : x ∈ Y then rank (e.symm ⟨x,hx⟩) else 0,?_⟩,?_⟩
  · intro x y hx hy hxy
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hy
    have h₁ : emb u ∈ Y := (e u).property
    have h₂ : emb v ∈ Y := (e v).property
    simp only [dif_pos h₁,dif_pos h₂]
    change rank (e.symm (e u)) < rank (e.symm (e v))
    simpa only [Equiv.symm_apply_apply] using hRank hu hv (show E.Arc u v from hxy)
  · simpa only [Finset.card_map, hCard] using hSize

end QuasiKernelBounds
