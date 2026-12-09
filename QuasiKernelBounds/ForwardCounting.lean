import QuasiKernelBounds.ForwardOrder

set_option autoImplicit false

open scoped BigOperators

namespace QuasiKernelBounds.Forward

open BorelGraphMission

universe u
variable {V : Type u} [Fintype V]

noncomputable def arcBit (D : Digraph V) (x y : V) : ℝ := by
  classical exact if D.Arc x y then 1 else 0

lemma arcBit_nonneg (D : Digraph V) (x y : V) : 0 ≤ arcBit D x y := by
  classical unfold arcBit; split <;> norm_num

noncomputable def neighbors (D : Digraph V) (v : V) : Finset V := by
  classical exact Finset.univ.filter (D.Adj v)

noncomputable def closedNeighbors (D : Digraph V) (v : V) : Finset V := by
  classical exact insert v (neighbors D v)

noncomputable def degree (D : Digraph V) (v : V) : ℝ := (neighbors D v).card

noncomputable def arcsBetween (D : Digraph V) (S T : Finset V) : ℝ :=
  ∑ x ∈ S, ∑ y ∈ T, arcBit D x y

noncomputable def arcsIn (D : Digraph V) (S : Finset V) : ℝ := arcsBetween D S S

noncomputable def arcCount (D : Digraph V) : ℝ := arcsIn D Finset.univ

lemma arcsIn_nonneg (D : Digraph V) (S : Finset V) : 0 ≤ arcsIn D S :=
  Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => arcBit_nonneg D x y

lemma arcCount_nonneg (D : Digraph V) : 0 ≤ arcCount D := arcsIn_nonneg D _

lemma adjacent_symm (D : Digraph V) {x y : V} : D.Adj x y ↔ D.Adj y x := or_comm

@[simp] lemma mem_neighbors (D : Digraph V) (x y : V) : y ∈ neighbors D x ↔ D.Adj x y := by
  classical simp [neighbors]

@[simp] lemma mem_closedNeighbors (D : Digraph V) (x y : V) :
    y ∈ closedNeighbors D x ↔ y = x ∨ D.Adj x y := by
  classical simp [closedNeighbors]

@[simp] lemma not_mem_own_neighbors (D : Digraph V) (x : V) : x ∉ neighbors D x := by
  simp [Digraph.Adj, D.loopless x]

@[simp] lemma mem_own_closedNeighbors (D : Digraph V) (x : V) :
    x ∈ closedNeighbors D x := by simp

lemma closedNeighbors_symm (D : Digraph V) {x y : V} :
    y ∈ closedNeighbors D x ↔ x ∈ closedNeighbors D y := by
  rw [mem_closedNeighbors, mem_closedNeighbors, eq_comm, adjacent_symm D]

lemma card_closedNeighbors (D : Digraph V) (x : V) :
    ((closedNeighbors D x).card : ℝ) = degree D x + 1 := by
  classical simp [degree, closedNeighbors, Finset.card_insert_of_notMem (not_mem_own_neighbors D x)]

lemma degree_nonneg (D : Digraph V) (x : V) : 0 ≤ degree D x := by
  unfold degree
  positivity

noncomputable def adjBit (D : Digraph V) (v w : V) : ℝ := by
  classical exact if D.Adj v w then 1 else 0

lemma degree_eq_sum (D : Digraph V) (v : V) :
    degree D v = ∑ w : V, adjBit D v w := by
  classical simp [degree, neighbors, adjBit]
lemma degree_eq_arcSum (D : Digraph V) (hD : IsOriented D) (v : V) :
    degree D v = ∑ w : V, (arcBit D v w + arcBit D w v) := by
  classical
  rw [degree_eq_sum]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hvw : D.Arc v w
  · simp [Digraph.Adj, adjBit, arcBit, hvw, hD hvw]
  · by_cases hwv : D.Arc w v <;> simp [Digraph.Adj, adjBit, arcBit, hvw, hwv]

lemma sum_degree (D : Digraph V) (hD : IsOriented D) :
    ∑ v : V, degree D v = 2 * arcCount D := by
  classical
  simp_rw [degree_eq_arcSum D hD, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun v w => arcBit D w v)]
  unfold arcCount arcsIn arcsBetween
  ring

lemma mean_degree_eq (D : Digraph V) (hD : IsOriented D) :
    meanUnderlyingDegree D = 2 * arcCount D / (Fintype.card V : ℝ) := by
  classical
  unfold meanUnderlyingDegree
  have h : ((Finset.univ.filter (fun xy : V × V => D.Adj xy.1 xy.2)).card : ℝ) =
      ∑ v : V, degree D v := by
    simp_rw [degree_eq_sum]
    rw [← Fintype.sum_prod_type (f := fun xy : V × V => adjBit D xy.1 xy.2)]
    simp [adjBit]
  dsimp only
  rw [h, sum_degree D hD]

private lemma split_univ_sum [DecidableEq V] (S : Finset V) (f : V → ℝ) :
    (∑ x : V, f x) = (∑ x ∈ S, f x) + ∑ x ∈ Sᶜ, f x := by
  exact (Finset.sum_add_sum_compl S f).symm

lemma arcs_removed (D : Digraph V) (hD : IsOriented D) (S : Finset V) [DecidableEq V] :
    arcCount D - arcsIn D Sᶜ = (∑ x ∈ S, degree D x) - arcsIn D S := by
  classical
  unfold arcCount arcsIn arcsBetween
  rw [split_univ_sum S fun x => ∑ y : V, arcBit D x y]
  simp_rw [split_univ_sum S fun y => arcBit D _ y]
  simp_rw [Finset.sum_add_distrib]
  have h : (∑ x ∈ S, degree D x) =
      (∑ x ∈ S, ∑ y ∈ S, arcBit D x y) +
        (∑ x ∈ S, ∑ y ∈ Sᶜ, arcBit D x y) +
        ((∑ x ∈ S, ∑ y ∈ S, arcBit D y x) +
         ∑ x ∈ S, ∑ y ∈ Sᶜ, arcBit D y x) := by
    simp_rw [degree_eq_arcSum D hD, Finset.sum_add_distrib]
    simp_rw [fun x : V => split_univ_sum S (fun y => arcBit D x y),
      fun x : V => split_univ_sum S (fun y => arcBit D y x),
      Finset.sum_add_distrib]
  rw [h, Finset.sum_comm (s := S) (t := S) (f := fun x y => arcBit D y x),
    Finset.sum_comm (s := S) (t := Sᶜ) (f := fun x y => arcBit D y x)]
  ring

lemma arcs_removed_singleton (D : Digraph V) (hD : IsOriented D) [DecidableEq V]
    (x : V) : arcCount D - arcsIn D ({x}ᶜ) = degree D x := by
  rw [arcs_removed D hD {x}]
  simp [arcsIn, arcsBetween, arcBit, D.loopless x]

lemma arcCount_induce (D : Digraph V) (S : Finset V) :
    arcCount (D.induce (S : Set V)) = arcsIn D S := by
  classical
  unfold arcCount arcsIn arcsBetween
  have hs (f : V → ℝ) :
      (∑ x : (S : Set V), f x) = ∑ x ∈ S, f x := by
    simp [← Finset.sum_attach S f]
  calc
    _ = ∑ x : (S : Set V), ∑ y : (S : Set V), arcBit D x y := rfl
    _ = _ := by
      simp_rw [hs]
      exact hs (fun x => ∑ y ∈ S, arcBit D x y)
/-- Sum of common out-of-pair undirected neighbors, counted once per arc. -/
noncomputable def commonCount (D : Digraph V) : ℝ := by
  classical
  exact ∑ x : V, ∑ y : V, arcBit D x y * ((neighbors D x ∩ neighbors D y).card : ℝ)

lemma commonCount_nonneg (D : Digraph V) : 0 ≤ commonCount D := by
  exact Finset.sum_nonneg fun x _ =>
    Finset.sum_nonneg fun y _ => mul_nonneg (arcBit_nonneg D x y) (Nat.cast_nonneg _)

lemma card_inter_closedNeighbors (D : Digraph V) {x y : V} (hxy : D.Arc x y) :
    letI : DecidableEq V := Classical.decEq V
    ((closedNeighbors D x ∩ closedNeighbors D y).card : ℝ) =
      ((neighbors D x ∩ neighbors D y).card : ℝ) + 2 := by
  classical
  have hne : x ≠ y := fun he => D.loopless x (he ▸ hxy)
  have hxy' : D.Adj x y := Or.inl hxy
  have hyx' : D.Adj y x := Or.inr hxy
  have hs : closedNeighbors D x ∩ closedNeighbors D y =
      insert x (insert y (neighbors D x ∩ neighbors D y)) := by
    ext z
    rcases eq_or_ne z x with rfl | hx
    · simp [hyx']
    · rcases eq_or_ne z y with rfl | hy
      · simp [hxy']
      · simp [hx, hy]
  rw [hs, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem]
  · simp
    ring
  · simp [Digraph.Adj, D.loopless]
  · simp [hne, Digraph.Adj, D.loopless]

lemma sum_closedNeighbors (D : Digraph V) (f : V → ℝ) :
    (∑ v : V, ∑ x ∈ closedNeighbors D v, f x) =
      ∑ x : V, (degree D x + 1) * f x := by
  classical
  calc
    _ = ∑ v : V, ∑ x : V, if x ∈ closedNeighbors D v then f x else 0 := by
      simp_rw [← Finset.sum_filter, Finset.filter_univ_mem]
    _ = ∑ x : V, ∑ v : V, if v ∈ closedNeighbors D x then f x else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro v _
      exact if_congr (closedNeighbors_symm D) rfl rfl
    _ = _ := by
      simp_rw [← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_const, nsmul_eq_mul,
        card_closedNeighbors]

lemma sum_arcsIn_closedNeighbors (D : Digraph V) :
    (∑ v : V, arcsIn D (closedNeighbors D v)) = 2 * arcCount D + commonCount D := by
  classical
  have h_expand (v : V) : arcsIn D (closedNeighbors D v) =
      ∑ x : V, ∑ y : V,
        if x ∈ closedNeighbors D v ∧ y ∈ closedNeighbors D v then arcBit D x y else 0 := by
    unfold arcsIn arcsBetween
    rw [← show (∑ x : V, if x ∈ closedNeighbors D v then
          (∑ y ∈ closedNeighbors D v, arcBit D x y) else 0) =
        (∑ x ∈ closedNeighbors D v, ∑ y ∈ closedNeighbors D v, arcBit D x y) by
      rw [← Finset.sum_filter, Finset.filter_univ_mem]]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x ∈ closedNeighbors D v
    · simp only [hx, if_true, true_and]
      rw [← Finset.sum_filter, Finset.filter_univ_mem]
    · simp [hx]
  calc
    _ = ∑ v : V, ∑ x : V, ∑ y : V,
        if x ∈ closedNeighbors D v ∧ y ∈ closedNeighbors D v then arcBit D x y else 0 :=
      Finset.sum_congr rfl fun v _ => h_expand v
    _ = ∑ x : V, ∑ y : V, ∑ v : V,
        if v ∈ closedNeighbors D x ∩ closedNeighbors D y then arcBit D x y else 0 := by
      rw [Finset.sum_comm (f := fun v x => ∑ y : V,
        if x ∈ closedNeighbors D v ∧ y ∈ closedNeighbors D v then arcBit D x y else 0)]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro v _
      apply if_congr
      · rw [Finset.mem_inter, ← closedNeighbors_symm D (x := v) (y := x),
          ← closedNeighbors_symm D (x := v) (y := y)]
      · rfl
      · rfl
    _ = ∑ x : V, ∑ y : V,
        (2 * arcBit D x y + arcBit D x y * ((neighbors D x ∩ neighbors D y).card : ℝ)) := by
      simp_rw [← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_const, nsmul_eq_mul]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      by_cases h : D.Arc x y
      · rw [card_inter_closedNeighbors D h]
        ring
      · simp [arcBit, h]
    _ = _ := by
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      rfl

end QuasiKernelBounds.Forward
