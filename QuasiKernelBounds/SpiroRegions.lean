import QuasiKernelBounds.CoveringStructure
import QuasiKernelBounds.PoolGraph

set_option autoImplicit false

namespace QuasiKernelBounds
namespace SpiroCounting

open BorelGraphMission

universe u v

variable {V : Type u} {W : Type v} [Fintype V] [Fintype W] [DecidableEq V]

/-- Pull back arcs along a vertex embedding. -/
def embedded (D : Digraph V) (e : W ↪ V) : Digraph W where
  Arc x y := D.Arc (e x) (e y)
  loopless x := D.loopless (e x)

/-- Subgraph from which every quasi-kernel extends back to the original graph. -/
def Liftable (D : Digraph V) (e : W ↪ V) : Prop :=
  ∀ T : Finset W, OutwardQuasiKernel (embedded D e) T →
    ∃ Q : Finset V, OutwardQuasiKernel D Q ∧ T.map e ⊆ Q

/-- Original eligible vertices that remain in the subgraph. -/
noncomputable def remaining (D : Digraph V) (e : W ↪ V) : Finset V :=
  (Finset.univ.map e) ∩ eligibleVertices D

/-- Number of arcs from an original eligible vertex into the chosen set of eligible heads. -/
noncomputable def load (D : Digraph V) (P : Finset V) : ℕ :=
  ((poolArcs D (eligibleVertices D)).filter fun a => a.2 ∈ P).card

theorem load_le_total (D : Digraph V) (P : Finset V) :
    load D P ≤ (poolArcs D (eligibleVertices D)).card :=
  Finset.card_filter_le _ _

theorem load_union (D : Digraph V) {P Q : Finset V} (h : Disjoint P Q) :
    load D (P ∪ Q) = load D P + load D Q := by
  unfold load
  have hfilter : (poolArcs D (eligibleVertices D)).filter (fun a => a.2 ∈ P ∪ Q) =
      (poolArcs D (eligibleVertices D)).filter (fun a => a.2 ∈ P ∨ a.2 ∈ Q) := by
    ext a
    simp only [Finset.mem_filter,Finset.mem_union]
  rw [hfilter, Finset.filter_or, Finset.card_union_of_disjoint]
  exact Finset.disjoint_left.mpr fun a ha hb =>
    Finset.disjoint_left.mp h (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2

theorem closedOut_map_embedded (D : Digraph V) (e : W ↪ V) (T : Finset W) :
    (closedOut (embedded D e) T).map e ⊆ closedOut D (T.map e) := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hy
  rcases (mem_closedOut _ _ _).mp hx with h | ⟨v,hv,hvx⟩
  · exact subset_closedOut _ _ (Finset.mem_map.mpr ⟨x,h,rfl⟩)
  · exact (mem_closedOut _ _ _).mpr (Or.inr ⟨e v,Finset.mem_map.mpr ⟨v,hv,rfl⟩,hvx⟩)

section Deletion

variable [DecidableEq W]

abbrev Residual (D : Digraph V) (e : W ↪ V) (I : Finset W) :=
  {x : W // x ∉ closedOut (embedded D e) I}

abbrev residualEmbedding (D : Digraph V) (e : W ↪ V) (I : Finset W) : Residual D e I ↪ V :=
  (subtypeEmbedding _).trans e

theorem liftable_residual (D : Digraph V) (e : W ↪ V) (hLift : Liftable D e)
    (I : Finset W) (hI : (embedded D e).IsIndependent (I : Set W)) :
    Liftable D (residualEmbedding D e I) := by
  intro T hT
  obtain ⟨Q,hQ,hTQ,_⟩ := liftQuasiKernel (embedded D e) I hI T hT
  obtain ⟨P,hP,hQP⟩ := hLift Q hQ
  refine ⟨P,hP,?_⟩
  rw [← Finset.map_map]
  exact (Finset.map_subset_map.mpr hTQ).trans hQP

theorem remaining_residual (D : Digraph V) (e : W ↪ V) (I : Finset W) :
    remaining D (residualEmbedding D e I) =
      remaining D e \ (closedOut (embedded D e) I).map e := by
  ext y
  constructor
  · intro hy
    obtain ⟨hImage,hEligible⟩ := Finset.mem_inter.mp hy
    obtain ⟨z,_,rfl⟩ := Finset.mem_map.mp hImage
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr
      ⟨Finset.mem_map.mpr ⟨(z.val : W), Finset.mem_univ _, rfl⟩,hEligible⟩,?_⟩
    rintro h
    obtain ⟨x,hx,he⟩ := Finset.mem_map.mp h
    have he' : x = z.val := e.injective he
    exact z.property (by rwa [← he'])
  · intro hy
    obtain ⟨hy,hy'⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨hImage,hEligible⟩ := Finset.mem_inter.mp hy
    obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hImage
    have hx : x ∉ closedOut (embedded D e) I := fun h =>
      hy' (Finset.mem_map.mpr ⟨x,h,rfl⟩)
    exact Finset.mem_inter.mpr
      ⟨Finset.mem_map.mpr ⟨⟨x,hx⟩,Finset.mem_univ _,rfl⟩,hEligible⟩

theorem remaining_residual_le_loss (D : Digraph V) (e : W ↪ V) (hLift : Liftable D e)
    {r : ℕ} (hr : ∀ Q : Finset V, OutwardQuasiKernel D Q →
      ((closedOut D Q) ∩ eligibleVertices D).card ≤ r)
    (I : Finset W) (hI : OutwardQuasiKernel (embedded D e) I) :
    (remaining D e).card ≤ (remaining D (residualEmbedding D e I)).card + r := by
  obtain ⟨Q,hQ,hIQ⟩ := hLift I hI
  let lost := (closedOut (embedded D e) I).map e ∩ remaining D e
  have hSub : lost ⊆ closedOut D Q ∩ eligibleVertices D := by
    intro x hx
    obtain ⟨hx,hR⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_inter.mpr
      ⟨closedOut_mono D hIQ (closedOut_map_embedded D e I hx), (Finset.mem_inter.mp hR).2⟩
  have hD : remaining D e \ lost = remaining D (residualEmbedding D e I) := by
    rw [remaining_residual]
    ext x
    simp [lost,Finset.mem_sdiff]
  have hCard := Finset.card_sdiff_add_card_eq_card
    (show lost ⊆ remaining D e from Finset.inter_subset_right)
  rw [hD] at hCard
  exact hCard ▸ Nat.add_le_add_left ((Finset.card_le_card hSub).trans (hr Q hQ)) _

theorem exists_maximal_kernel (E : Digraph W) :
    ∃ I : Finset W, OutwardQuasiKernel E I ∧
      ∀ x ∉ closedOut E I, ∃ y ∈ I, E.Arc x y := by
  let candidates := (Finset.univ : Finset W).powerset.filter (fun T =>
    @decide (OutwardQuasiKernel E T) (Classical.propDecidable _) = true)
  obtain ⟨Q,hQ⟩ := existsOutwardQuasiKernel E
  have hne : candidates.Nonempty := ⟨Q, by simp [candidates,hQ]⟩
  obtain ⟨I,hI,hMax⟩ := candidates.exists_max_image Finset.card hne
  have hI' : OutwardQuasiKernel E I := by simpa [candidates] using hI
  refine ⟨I,hI',?_⟩
  intro x hx
  by_contra! h
  have hxI : x ∉ I := fun hx' => hx (subset_closedOut _ _ hx')
  have hNew : OutwardQuasiKernel E (insert x I) := by
    refine ⟨?_, fun y => closedOut_mono E (closedOut_mono E (Finset.subset_insert _ _)) (hI'.2 y)⟩
    intro y z hy hz hArc
    have hy' : y ∈ insert x I := hy
    have hz' : z ∈ insert x I := hz
    rcases Finset.mem_insert.mp hy' with ey | hyI
    · rcases Finset.mem_insert.mp hz' with ez | hzI
      · rw [ey,ez] at hArc
        exact E.loopless x hArc
      · exact h z hzI (by rwa [← ey])
    · rcases Finset.mem_insert.mp hz' with ez | hzI
      · exact hx ((mem_closedOut _ _ _).mpr (Or.inr ⟨y,hyI,by rwa [← ez]⟩))
      · exact hI'.1 hyI hzI hArc
  have hContr := hMax (insert x I) (by simp [candidates,hNew])
  rw [Finset.card_insert_of_notMem hxI] at hContr
  omega

/-- A maximal quasi-kernel receives an arc from each surviving eligible vertex. -/
theorem load_pivot_ge_remaining (D : Digraph V) (e : W ↪ V) (I : Finset W)
    (hI : ∀ x ∉ closedOut (embedded D e) I, ∃ y ∈ I, (embedded D e).Arc x y)
    (hEligible : I.map e ⊆ eligibleVertices D) :
    (remaining D (residualEmbedding D e I)).card ≤ load D (I.map e) := by
  classical
  let S := remaining D (residualEmbedding D e I)
  have hall (x : S) : ∃ y ∈ I.map e, D.Arc x.val y := by
    obtain ⟨z,_,hz⟩ := Finset.mem_map.mp (Finset.mem_inter.mp x.property).1
    obtain ⟨y,hy,hzy⟩ := hI z.val z.property
    exact ⟨e y,Finset.mem_map.mpr ⟨y,hy,rfl⟩,hz ▸ hzy⟩
  choose f hf ha using hall
  let arcs := (poolArcs D (eligibleVertices D)).filter fun a => a.2 ∈ I.map e
  have hi : Function.Injective (fun x : S => (x.val,f x)) := fun x y h =>
    Subtype.ext (congrArg Prod.fst h)
  have hmem (x : S) : (x.val,f x) ∈ arcs := Finset.mem_filter.mpr
    ⟨(mem_poolArcs _ _ _).2 ⟨⟨(Finset.mem_inter.mp x.property).2,hEligible (hf x)⟩,ha x⟩,hf x⟩
  have hCard := Fintype.card_le_of_injective (fun x : S => (⟨(x.val,f x),hmem x⟩ : arcs))
    (fun _ _ h => hi (congrArg Subtype.val h))
  simpa only [Fintype.card_coe] using hCard

end Deletion
end SpiroCounting
end QuasiKernelBounds
