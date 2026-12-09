import QuasiKernelBounds.SamplerTournamentDegree
import Mathlib.GroupTheory.Perm.Fin

set_option autoImplicit false

namespace QuasiKernelBounds

open BorelGraphMission
open scoped BigOperators

theorem exists_forwardMaximum {V : Type*} [Fintype V] {k : ℕ} (D : Digraph V)
    (label : V → Fin k) (order : Equiv.Perm (Fin k)) :
    ∃ S : Finset V, IsForward D label order S ∧ S.card = forwardMaximum D label order := by
  classical
  let options := ((Finset.univ : Finset V).powerset.filter (IsForward D label order))
  have h : options.Nonempty := ⟨∅, by simp [options, IsForward]⟩
  obtain ⟨S, hS, he⟩ := options.exists_mem_eq_sup h Finset.card
  exact ⟨S, (Finset.mem_filter.mp hS).2, he.symm⟩

theorem card_le_forwardMaximum {V : Type*} [Fintype V] {k : ℕ} (D : Digraph V)
    (label : V → Fin k) (order : Equiv.Perm (Fin k)) (S : Finset V)
    (h : IsForward D label order S) : S.card ≤ forwardMaximum D label order := by
  classical
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), h⟩)

/-- Relabel an induced subgraph along an embedding of vertex types. -/
def pullDigraph {V U : Type*} (D : Digraph V) (f : U → V) : Digraph U where
  Arc x y := D.Arc (f x) (f y)
  loopless x := D.loopless (f x)

theorem IsTournament.pull {V U : Type*} {D : Digraph V} (h : IsTournament D)
    (e : U ↪ V) : IsTournament (pullDigraph D e) := by
  refine ⟨fun _ _ hx => h.1 hx, ?_⟩
  intro x y hxy
  exact h.2 (fun he => hxy (e.injective he))

noncomputable def outEmbedding {m : ℕ} (D : Digraph (Fin m)) (v : Fin m) :
    Fin (outDegree D v) ↪ Fin m :=
  ((outNeighborsWithin D Finset.univ v).orderIsoOfFin rfl).toEquiv.toEmbedding.trans
    ⟨Subtype.val, Subtype.val_injective⟩

theorem outEmbedding_arc {m : ℕ} (D : Digraph (Fin m)) (v : Fin m) (i : Fin (outDegree D v)) :
    D.Arc v (outEmbedding D v i) := by
  classical
  exact (Finset.mem_filter.mp
    (((outNeighborsWithin D Finset.univ v).orderIsoOfFin rfl) i).property).2

private theorem outEmbedding_ne {m : ℕ} (D : Digraph (Fin m)) (v : Fin m) (i : Fin (outDegree D v)) :
    outEmbedding D v i ≠ v := by
  intro he
  apply D.loopless v
  simpa only [he] using outEmbedding_arc D v i

private def firstOrder {m : ℕ} (v : Fin (m + 1)) (ρ : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (m + 1)) :=
  (Equiv.Perm.decomposeFin.symm (v, ρ)).symm

private theorem firstOrder_zero {m : ℕ} (v : Fin (m + 1)) (ρ : Equiv.Perm (Fin m)) :
    firstOrder v ρ v = 0 := by
  unfold firstOrder
  apply (Equiv.Perm.decomposeFin.symm (v, ρ)).injective
  simp

private noncomputable def removeFirst {m : ℕ} (v : Fin (m + 1)) (x : Fin (m + 1))
    (h : x ≠ v) : Fin m :=
  (Equiv.swap 0 v x).pred (by
    intro hzero
    apply h
    have h' := congrArg (Equiv.swap 0 v) hzero
    simpa using h')

private theorem swap_removeFirst {m : ℕ} (v : Fin (m + 1)) (x : Fin (m + 1)) (h : x ≠ v) :
    Equiv.swap 0 v (removeFirst v x h).succ = x := by
  simp [removeFirst]

private theorem firstOrder_removeFirst {m : ℕ} (v : Fin (m + 1)) (ρ : Equiv.Perm (Fin m))
    (x : Fin (m + 1)) (h : x ≠ v) :
    firstOrder v ρ x = (ρ.symm (removeFirst v x h)).succ := by
  unfold firstOrder
  apply (Equiv.Perm.decomposeFin.symm (v, ρ)).injective
  simp [swap_removeFirst]

private noncomputable def outInRest {m : ℕ} (D : Digraph (Fin (m + 1))) (v : Fin (m + 1)) :
    Fin (outDegree D v) ↪ Fin m := by
  let e := outEmbedding D v
  let hv (i : Fin (outDegree D v)) : e i ≠ v := outEmbedding_ne D v i
  refine ⟨fun i => removeFirst v (e i) (hv i), fun i j hij => ?_⟩
  apply e.injective
  simpa only [swap_removeFirst] using congrArg (fun t : Fin m => Equiv.swap 0 v t.succ) hij

private lemma firstOrder_out {m : ℕ} (D : Digraph (Fin (m + 1))) (v : Fin (m + 1))
    (ρ : Equiv.Perm (Fin m)) (i : Fin (outDegree D v)) :
    firstOrder v ρ (outEmbedding D v i) = (ρ.symm (outInRest D v i)).succ :=
  firstOrder_removeFirst v ρ _ (outEmbedding_ne D v i)

private theorem max_first_ge {m : ℕ} (D : Digraph (Fin (m + 1))) (hD : IsTournament D)
    (v : Fin (m + 1)) (ρ : Equiv.Perm (Fin m)) :
    1 + forwardMaximum (pullDigraph D (outEmbedding D v)) id
      (restrictOrder (outInRest D v) ρ.symm) ≤ forwardMaximum D id (firstOrder v ρ) := by
  classical
  let e := outEmbedding D v
  have hne (i : Fin (outDegree D v)) : e i ≠ v := outEmbedding_ne D v i
  obtain ⟨S, hS, hcard⟩ := exists_forwardMaximum (pullDigraph D e) id
    (restrictOrder (outInRest D v) ρ.symm)
  let Q := insert v (S.map e)
  have hv : v ∉ S.map e := by
    intro hv
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hv
    exact hne i hi
  have hQ : IsForward D id (firstOrder v ρ) Q := by
    intro x y hx hy hxy
    rcases Finset.mem_insert.mp hx with hx | hx <;> rcases Finset.mem_insert.mp hy with hy | hy
    · exact (D.loopless v (by simpa only [hx, hy] using hxy)).elim
    · subst x
      obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hy
      subst y
      change firstOrder v ρ v < firstOrder v ρ (outEmbedding D v j)
      rw [firstOrder_zero, firstOrder_out]
      exact Fin.succ_pos _
    · subst y
      obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hx
      subst x
      exact (hD.1 (outEmbedding_arc D v i) hxy).elim
    · obtain ⟨i, hi, hei⟩ := Finset.mem_map.mp hx
      obtain ⟨j, hj, hej⟩ := Finset.mem_map.mp hy
      subst x
      subst y
      have h := (restrictOrder_lt_iff (outInRest D v) ρ.symm i j).mp (hS hi hj hxy)
      change firstOrder v ρ (outEmbedding D v i) < firstOrder v ρ (outEmbedding D v j)
      simpa only [firstOrder_out, Fin.succ_lt_succ_iff] using h
  have hh := card_le_forwardMaximum D id (firstOrder v ρ) Q hQ
  simpa [Q, Finset.card_insert_of_notMem hv, hcard, Nat.add_comm] using hh

private def orderFromFirst {m : ℕ} : (Fin (m + 1) × Equiv.Perm (Fin m)) ≃ Equiv.Perm (Fin (m + 1)) :=
  Equiv.Perm.decomposeFin.symm.trans
    ⟨Equiv.symm, Equiv.symm, Equiv.symm_symm, Equiv.symm_symm⟩

private lemma flatMean_prod {V W : Type*} [Fintype V] [Fintype W] (f : V × W → ℝ) :
    flatMean f = flatMean (fun x => flatMean (fun y => f (x, y))) := by
  simp only [flatMean, Fintype.card_prod, Fintype.sum_prod_type, Nat.cast_mul, ← Finset.sum_div]
  ring

set_option maxHeartbeats 500000 in
private theorem mean_first_ge {m : ℕ} (D : Digraph (Fin (m + 1))) (hD : IsTournament D) :
    1 + flatMean (fun v => meanForwardSet (pullDigraph D (outEmbedding D v)) id) ≤
      meanForwardSet D id := by
  have h := flatMean_equiv (orderFromFirst (m := m)) (fun π => (forwardMaximum D id π : ℝ))
  change flatMean (fun v : Fin (m + 1) × Equiv.Perm (Fin m) =>
    (forwardMaximum D id (firstOrder v.1 v.2) : ℝ)) = meanForwardSet D id at h
  rw [flatMean_prod] at h
  rw [← h, add_comm 1, ← flatMean_add_const]
  apply flatMean_mono
  intro v
  let hsymm : Equiv.Perm (Equiv.Perm (Fin m)) :=
    ⟨Equiv.symm, Equiv.symm, Equiv.symm_symm, Equiv.symm_symm⟩
  have hm : flatMean (fun ρ : Equiv.Perm (Fin m) => (forwardMaximum (pullDigraph D (outEmbedding D v)) id
        (restrictOrder (outInRest D v) ρ.symm) : ℝ)) =
      meanForwardSet (pullDigraph D (outEmbedding D v)) id := by
    change flatMean (fun ρ => (forwardMaximum (pullDigraph D (outEmbedding D v)) id
      (restrictOrder (outInRest D v) (hsymm ρ)) : ℝ)) = _
    rw [flatMean_equiv hsymm (fun ρ => (forwardMaximum (pullDigraph D (outEmbedding D v)) id
      (restrictOrder (outInRest D v) ρ) : ℝ))]
    exact flatMean_restrictOrder (outInRest D v)
      (fun ρ => (forwardMaximum (pullDigraph D (outEmbedding D v)) id ρ : ℝ))
  rw [← hm, ← flatMean_add_const]
  apply flatMean_mono
  intro ρ
  have hcast := (Nat.cast_le (α := ℝ)).mpr (max_first_ge D hD v ρ)
  simpa only [Nat.cast_add, Nat.cast_one, add_comm] using hcast

theorem mean_forward_tournament_log (m : ℕ) (D : Digraph (Fin m)) (hD : IsTournament D) :
    (1 / 3 : ℝ) * Real.log ((m : ℝ) + 1) ≤ meanForwardSet D id := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero =>
      simp only [Nat.cast_zero, zero_add, Real.log_one, mul_zero]
      unfold meanForwardSet
      positivity
    | succ m =>
      have hdeg (v : Fin (m + 1)) : outDegree D v < m + 1 := by
        simpa using outDegree_le D v
      have hsub (v : Fin (m + 1)) :
          (1 / 3 : ℝ) * Real.log ((outDegree D v : ℝ) + 1) ≤
            meanForwardSet (pullDigraph D (outEmbedding D v)) id :=
        ih _ (hdeg v) _ (hD.pull _)
      have hs := flatMean_mono hsub
      rw [flatMean_mul_left] at hs
      have hd := avg_log_outdegree (m := m + 1) (by omega) D hD
      have hfirst := mean_first_ge D hD
      linarith only [hs, hd, hfirst]

end QuasiKernelBounds
