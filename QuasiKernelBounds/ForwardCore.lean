import QuasiKernelBounds.ForwardCounting
import QuasiKernelBounds.Transport

set_option autoImplicit false

open scoped BigOperators

namespace QuasiKernelBounds.Forward

open BorelGraphMission

universe u v

variable {V : Type u} {W : Type v} [Fintype V] [Fintype W]

lemma card_le_forwardMaximum {k : ℕ} (D : Digraph V) (label : V → Fin k)
    (order : Equiv.Perm (Fin k)) {S : Finset V} (hS : IsForward D label order S) :
    S.card ≤ forwardMaximum D label order := by
  classical
  unfold forwardMaximum
  exact Finset.le_sup (f := Finset.card) (by simp [hS])

lemma exists_forwardMaximum {k : ℕ} (D : Digraph V) (label : V → Fin k)
    (order : Equiv.Perm (Fin k)) :
    ∃ S : Finset V, IsForward D label order S ∧ S.card = forwardMaximum D label order := by
  classical
  let A := (Finset.univ : Finset V).powerset.filter (IsForward D label order)
  have hn : (∅ : Finset V) ∈ A := by simp [A, IsForward]
  obtain ⟨S, hS, hm⟩ := Finset.exists_max_image A Finset.card ⟨∅, hn⟩
  refine ⟨S, (Finset.mem_filter.mp hS).2, ?_⟩
  exact le_antisymm (Finset.le_sup (f := Finset.card) hS) (Finset.sup_le hm)

lemma isForward_independent {k : ℕ} (D : Digraph V) (label : V → Fin k)
    (order : Equiv.Perm (Fin k)) {S : Finset V} (hS : D.IsIndependent (S : Set V)) :
    IsForward D label order S :=
  fun _ _ hx hy harc => (hS hx hy harc).elim

lemma forwardSet_acyclic {k : ℕ} (D : Digraph V) (label : V → Fin k)
    (order : Equiv.Perm (Fin k)) {S : Finset V} (hS : IsForward D label order S) :
    InducedAcyclic D S :=
  ⟨fun x => (order (label x)).val, fun _ _ hx hy hxy => hS hx hy hxy⟩

lemma mean_def {k : ℕ} (D : Digraph V) (label : V → Fin k) :
    meanForwardSet D label = flatMean (fun p => (forwardMaximum D label p : ℝ)) := rfl

lemma lower_bound_acyclic {k : ℕ} (D : Digraph V) (label : V → Fin k) {r : ℝ}
    (h : r ≤ meanForwardSet D label) :
    ∃ S : Finset V, InducedAcyclic D S ∧ r ≤ (S.card : ℝ) := by
  obtain ⟨p, _, hp⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Equiv.Perm (Fin k))) (forwardMaximum D label)
    (Finset.univ_nonempty)
  obtain ⟨S, hS, hcard⟩ := exists_forwardMaximum D label p
  refine ⟨S, forwardSet_acyclic D label p hS, h.trans ?_⟩
  rw [mean_def, ← flatMean_const (Ω := Equiv.Perm (Fin k)) (S.card : ℝ)]
  apply flatMean_mono
  intro i
  have hi := hp i (Finset.mem_univ _)
  exact_mod_cast hi.trans_eq hcard.symm

lemma forwardMaximum_map {j k : ℕ} (e : V ↪ W)
    (D : Digraph V) (G : Digraph W) (lab : V → Fin j) (lab' : W → Fin k)
    (π : Equiv.Perm (Fin j)) (π' : Equiv.Perm (Fin k))
    (h : ∀ S : Finset V, IsForward D lab π S → IsForward G lab' π' (S.map e)) :
    forwardMaximum D lab π ≤ forwardMaximum G lab' π' := by
  obtain ⟨S, hS, hcard⟩ := exists_forwardMaximum D lab π
  rw [← hcard, ← Finset.card_map e]
  exact card_le_forwardMaximum G lab' π' (h S hS)

lemma forward_induce_map {k : ℕ} (D : Digraph V) (T : Finset V) (label : V → Fin k)
    (p : Equiv.Perm (Fin k)) (S : Finset (T : Set V))
    (hS : IsForward (D.induce (T : Set V)) (fun x => label x) p S) :
    IsForward D label p (S.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  intro a b ha hb harc
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hb
  exact hS hx hy harc

lemma mean_induce_le {k : ℕ} (D : Digraph V) (T : Finset V) (label : V → Fin k) :
    meanForwardSet (D.induce (T : Set V)) (fun x => label x) ≤ meanForwardSet D label := by
  rw [mean_def, mean_def]
  apply flatMean_mono
  intro p
  exact_mod_cast forwardMaximum_map ⟨Subtype.val, Subtype.val_injective⟩
    (D.induce (T : Set V)) D (fun x => label x) label p p (forward_induce_map D T label p)

lemma mean_induce_add_one_le {k : ℕ} (D : Digraph V) (v : V)
    (T : Finset V) (hT : ∀ x ∈ T, x ≠ v ∧ ¬D.Adj v x) (label : V → Fin k) :
    meanForwardSet (D.induce (T : Set V)) (fun x => label x) + 1 ≤ meanForwardSet D label := by
  classical
  rw [mean_def, mean_def, ← flatMean_add_const]
  apply flatMean_mono
  intro p
  obtain ⟨S, hS, hSc⟩ := exists_forwardMaximum (D.induce (T : Set V))
    (fun x => label x) p
  let S' : Finset V := S.map ⟨Subtype.val, Subtype.val_injective⟩
  have hS' := forward_induce_map D T label p S hS
  have hTv : ∀ x ∈ S', x ≠ v ∧ ¬D.Adj v x := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
    exact hT y y.property
  have hF : IsForward D label p (insert v S') := by
    intro x y hx hy hxy
    rcases Finset.mem_insert.mp hx with he | hx'
    · subst x
      rcases Finset.mem_insert.mp hy with he | hy'
      · subst y
        exact (D.loopless _ hxy).elim
      · exact ((hTv y hy').2 (Or.inl hxy)).elim
    · rcases Finset.mem_insert.mp hy with he | hy'
      · subst y
        exact ((hTv x hx').2 (Or.inr hxy)).elim
      · exact hS' hx' hy' hxy

  have hv : v ∉ S' := fun hv => (hTv v hv).1 rfl
  have hnat := card_le_forwardMaximum D label p hF
  rw [Finset.card_insert_of_notMem hv, Finset.card_map, hSc] at hnat
  exact_mod_cast hnat

lemma arcCount_relabel (e : W ≃ V) (D : Digraph V) : arcCount (relabel e D) = arcCount D := by
  unfold arcCount arcsIn arcsBetween
  calc
    _ = ∑ xy : W × W, arcBit (relabel e D) xy.1 xy.2 :=
      (Fintype.sum_prod_type _).symm
    _ = ∑ xy : V × V, arcBit D xy.1 xy.2 :=
      Fintype.sum_equiv (e.prodCongr e) _ _ (fun _ => rfl)
    _ = _ := Fintype.sum_prod_type _

lemma forwardMaximum_relabel {k : ℕ} (e : W ≃ V) (D : Digraph V) (label : V → Fin k)
    (p : Equiv.Perm (Fin k)) :
    forwardMaximum (relabel e D) (label ∘ e) p = forwardMaximum D label p := by
  apply le_antisymm
  · apply forwardMaximum_map e.toEmbedding (relabel e D) D (label ∘ e) label p p
    intro S hS x y hx hy hxy
    obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp hy
    exact hS hx' hy' hxy
  · apply forwardMaximum_map e.symm.toEmbedding D (relabel e D) label (label ∘ e) p p
    intro S hS x y hx hy hxy
    obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp hy
    change D.Arc (e (e.symm x')) (e (e.symm y')) at hxy
    simpa only [Function.comp_apply, Equiv.toEmbedding_apply, Equiv.apply_symm_apply] using
      hS hx' hy' (by simpa only [Equiv.apply_symm_apply] using hxy)

lemma meanForwardSet_relabel {k : ℕ} (e : W ≃ V) (D : Digraph V) (label : V → Fin k) :
    meanForwardSet (relabel e D) (label ∘ e) = meanForwardSet D label := by
  simp_rw [mean_def, forwardMaximum_relabel]

/-- The auxiliary forward estimate, with a coefficient and a degree offset. -/
def HasForwardBound (g a : ℝ) : Prop :=
  ∀ (n k : ℕ) (D : Digraph (Fin n)) (label : Fin n → Fin k),
    IsOriented D → ProperLabeling D label →
    g*(n : ℝ)^2/(2*arcCount D+a*n) ≤ meanForwardSet D label

lemma proper_relabel {k : ℕ} (e : W ≃ V) {D : Digraph V} {label : V → Fin k}
    (h : ProperLabeling D label) : ProperLabeling (relabel e D) (label ∘ e) :=
  fun _ _ hxy => h hxy

lemma forward_bound_fin {g a : ℝ} {N k : ℕ}
    (h : ∀ n < N, ∀ (j : ℕ) (G : Digraph (Fin n)) (lab : Fin n → Fin j),
      IsOriented G → ProperLabeling G lab →
        g*(n : ℝ)^2/(2*arcCount G + a*n) ≤ meanForwardSet G lab)
    (D : Digraph V) (label : V → Fin k)
    (hcard : Fintype.card V < N) (hD : IsOriented D) (hlabel : ProperLabeling D label) :
    g*(Fintype.card V : ℝ)^2/(2*arcCount D + a*Fintype.card V) ≤ meanForwardSet D label := by
  classical
  let e := (Fintype.equivFin V).symm
  simpa only [arcCount_relabel, meanForwardSet_relabel] using
    h _ hcard k (relabel e D) (label ∘ e) ((relabel_oriented_iff e D).2 hD)
      (proper_relabel e hlabel)

lemma forward_bound_fintype {g a : ℝ} {k : ℕ} (h : HasForwardBound g a)
    (D : Digraph V) (label : V → Fin k) (hD : IsOriented D) (hlabel : ProperLabeling D label) :
    g*(Fintype.card V : ℝ)^2/(2*arcCount D + a*Fintype.card V) ≤ meanForwardSet D label :=
  forward_bound_fin (N := Fintype.card V + 1) (fun n _ => h n)
    D label (Nat.lt_succ_self _) hD hlabel

end QuasiKernelBounds.Forward
