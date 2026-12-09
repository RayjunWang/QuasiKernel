import QuasiKernelBounds.ForwardPriority
import QuasiKernelBounds.ForwardNumeric

set_option autoImplicit false

open scoped BigOperators

namespace QuasiKernelBounds.Forward

open BorelGraphMission

universe u v

variable {V : Type u} [Fintype V] [LinearOrder V]

noncomputable def center (D : Digraph V) (π : Equiv.Perm V) (x : V) : V :=
  priorityMin π (closedNeighbors D x) ⟨x, mem_own_closedNeighbors D x⟩

lemma center_mem (D : Digraph V) (π : Equiv.Perm V) (x : V) :
    center D π x ∈ closedNeighbors D x :=
  priorityMin_mem _ _ _

lemma center_le (D : Digraph V) (π : Equiv.Perm V) {x y : V}
    (hy : y ∈ closedNeighbors D x) : π (center D π x) ≤ π y :=
  priorityMin_le _ _ _ hy

lemma card_center_class_le (D : Digraph V) (π : Equiv.Perm V) (v : V) :
    Fintype.card {x // center D π x = v} ≤ (closedNeighbors D v).card := by
  let map : {x // center D π x = v} → closedNeighbors D v := fun x =>
    ⟨x.val, (closedNeighbors_symm D).mp (by simpa only [x.property] using center_mem D π x.val)⟩
  exact Fintype.card_coe (closedNeighbors D v) ▸ Fintype.card_le_of_injective map
    (fun _ _ h => Subtype.ext (congrArg (fun y : closedNeighbors D v => (y : V)) h))

/-- A local minimum of the randomly permuted priorities is an independent set. -/
noncomputable def localMinima (D : Digraph V) (π : Equiv.Perm V) : Finset V :=
  Finset.univ.filter (fun x => center D π x = x)

lemma localMinima_independent (D : Digraph V) (π : Equiv.Perm V) :
    D.IsIndependent (localMinima D π : Set V) := by
  intro x y hx hy ha
  have hxc : center D π x = x := (Finset.mem_filter.mp hx).2
  have hyc : center D π y = y := (Finset.mem_filter.mp hy).2
  have hx' : x ∈ closedNeighbors D y := (mem_closedNeighbors D y x).2 (Or.inr (Or.inr ha))
  have hy' : y ∈ closedNeighbors D x := (mem_closedNeighbors D x y).2 (Or.inr (Or.inl ha))
  have hle₁ := center_le D π hy'
  have hle₂ := center_le D π hx'
  rw [hxc] at hle₁
  rw [hyc] at hle₂
  have he := π.injective (hle₁.antisymm hle₂)
  exact D.loopless x (he ▸ ha)

lemma carowei (D : Digraph V) (hD : IsOriented D) :
    ∃ S : Finset V, D.IsIndependent (S : Set V) ∧
      (Fintype.card V : ℝ)^2 / (2 * arcCount D + Fintype.card V) ≤ (S.card : ℝ) := by
  obtain ⟨π, hπ⟩ := exists_ge_flatMean (fun π : Equiv.Perm V => (localMinima D π).card)
  refine ⟨localMinima D π, localMinima_independent D π, ?_⟩
  have hmean : flatMean (fun π : Equiv.Perm V => ((localMinima D π).card : ℝ)) =
      ∑ x : V, 1 / (degree D x + 1) := by
    simp_rw [localMinima, Finset.natCast_card_filter]
    rw [flatMean_sum]
    apply Finset.sum_congr rfl
    intro x _
    unfold center
    rw [priorityMin_mean_eq _ _ (mem_own_closedNeighbors D x), card_closedNeighbors]
  have hcs := Finset.sq_sum_div_le_sum_sq_div (Finset.univ : Finset V)
    (fun _ => (1 : ℝ)) (g := fun x => degree D x + 1)
    (fun x _ => by linarith [degree_nonneg D x])
  simp only [Finset.sum_const, Finset.card_univ, nsmul_one, one_pow, Finset.sum_add_distrib,
    sum_degree D hD] at hcs
  exact hcs.trans (hmean ▸ hπ)

lemma one_one_bound : HasForwardBound 1 1 := by
  intro n k D label hD _
  obtain ⟨S, hS, hs⟩ := carowei D hD
  rw [mean_def, one_mul, one_mul]
  simp only [Fintype.card_fin] at hs
  apply hs.trans
  change (S.card : ℝ) ≤ flatMean (fun p => (forwardMaximum D label p : ℝ))
  rw [← flatMean_const (Ω := Equiv.Perm (Fin k)) (S.card : ℝ)]
  apply flatMean_mono
  intro p
  exact_mod_cast card_le_forwardMaximum D label p (isForward_independent D label p hS)

def crossGraph {C : Type v} (D : Digraph V) (classOf : V → C) : Digraph V where
  Arc x y := D.Arc x y ∧ classOf x ≠ classOf y
  loopless x h := D.loopless x h.1

lemma crossGraph_oriented {C : Type v} (D : Digraph V) (hD : IsOriented D)
    (classOf : V → C) : IsOriented (crossGraph D classOf) :=
  fun _ _ hxy hyx => hD hxy.1 hyx.1

lemma crossGraph_proper {C : Type v} (D : Digraph V) (classOf : V → C)
    {k : ℕ} {label : V → Fin k} (hlabel : ProperLabeling D label) :
    ProperLabeling (crossGraph D classOf) label :=
  fun _ _ hxy => hlabel hxy.1

private noncomputable def sameClassArcs (D : Digraph V) (π : Equiv.Perm V) : ℝ :=
  ∑ x : V, ∑ y : V, arcBit D x y * (if center D π x = center D π y then 1 else 0)

private lemma arcCount_crossGraph_center (D : Digraph V) (π : Equiv.Perm V) :
    arcCount (crossGraph D (center D π)) = arcCount D - sameClassArcs D π := by
  unfold arcCount arcsIn arcsBetween sameClassArcs
  simp_rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  classical
  by_cases h : center D π x = center D π y
  · simp [crossGraph, arcBit, h]
  · simp [crossGraph, arcBit, h]

private lemma center_eq_of_priorityMin_common (D : Digraph V) (π : Equiv.Perm V) (x y : V)
    (hU : (closedNeighbors D x ∪ closedNeighbors D y).Nonempty)
    (h : priorityMin π (closedNeighbors D x ∪ closedNeighbors D y) hU ∈
      neighbors D x ∩ neighbors D y) : center D π x = center D π y := by
  have hx := (Finset.mem_inter.mp h).1
  have hy := (Finset.mem_inter.mp h).2
  exact (priorityMin_of_subset π _ hU Finset.subset_union_left
      ((mem_closedNeighbors D x _).2 (Or.inr ((mem_neighbors D x _).1 hx)))).trans
    (priorityMin_of_subset π _ hU Finset.subset_union_right
      ((mem_closedNeighbors D y _).2 (Or.inr ((mem_neighbors D y _).1 hy)))).symm

private lemma center_probability_lower (D : Digraph V) {d : ℝ} (hd : 0 < d)
    (hΔ : ∀ v, degree D v + 1 ≤ 3*d/2) (x y : V) :
    ((neighbors D x ∩ neighbors D y).card : ℝ) / (3*d) ≤
      flatMean (fun π : Equiv.Perm V => if center D π x = center D π y then (1 : ℝ) else 0) := by
  let U := closedNeighbors D x ∪ closedNeighbors D y
  have hU : U.Nonempty := ⟨x, Finset.mem_union_left _ (mem_own_closedNeighbors D x)⟩
  have hU0 : 0 < (U.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hU
  have hU' : (U.card : ℝ) ≤ 3*d := by
    have hcard : (U.card : ℝ) ≤ (closedNeighbors D x).card + (closedNeighbors D y).card := by
      exact_mod_cast Finset.card_union_le (closedNeighbors D x) (closedNeighbors D y)
    linarith only [hcard, card_closedNeighbors D x, card_closedNeighbors D y, hΔ x, hΔ y]
  have hsubset : neighbors D x ∩ neighbors D y ⊆ U := by
    intro z hz
    have hzx := (Finset.mem_inter.mp hz).1
    exact Finset.mem_union_left _ ((mem_closedNeighbors D x z).2 (Or.inr ((mem_neighbors D x z).1 hzx)))
  calc
    _ ≤ ((neighbors D x ∩ neighbors D y).card : ℝ) / (U.card : ℝ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) hU0 hU'
    _ = flatMean (fun π : Equiv.Perm V =>
        if priorityMin π U hU ∈ neighbors D x ∩ neighbors D y then (1 : ℝ) else 0) :=
      (priorityMin_mean_mem U hU hsubset).symm
    _ ≤ _ := by
      apply flatMean_mono
      intro π
      by_cases hs : priorityMin π U hU ∈ neighbors D x ∩ neighbors D y
      · simp [hs, center_eq_of_priorityMin_common D π x y hU hs]
      · simp only [hs, if_false]
        split <;> norm_num

/-- There is a fixed center partition with the required number of internal arcs. -/
lemma exists_center_partition (D : Digraph V) {d g : ℝ}
    (hg : 0 < g) (hd : 0 < d) (hΔ : ∀ v, degree D v + 1 ≤ 3*d/2)
    (hm : d * (Fintype.card V : ℝ) = 2 * arcCount D)
    (hC : (Fintype.card V : ℝ) * d^2 / (4*g) ≤ commonCount D) :
    ∃ π : Equiv.Perm V,
      arcCount (crossGraph D (center D π)) ≤ arcCount D * (1 - 1/(8*g)) := by
  classical
  obtain ⟨π, hπ⟩ := exists_ge_flatMean (sameClassArcs D)
  refine ⟨π, ?_⟩
  rw [arcCount_crossGraph_center]
  have hInner : commonCount D / (3*d) ≤ flatMean (sameClassArcs D) := by
    unfold commonCount sameClassArcs
    simp_rw [Finset.sum_div, flatMean_sum, flatMean_mul_left]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (arcBit_nonneg D x y)
    convert center_probability_lower D hd hΔ x y using 3
    exact congrArg (fun i : DecidableEq V =>
      (@Inter.inter (Finset V) (@Finset.instInter V i) (neighbors D x) (neighbors D y)).card)
      (Subsingleton.elim _ _)
  have hC' : arcCount D / (8*g) ≤ commonCount D / (3*d) := by
    have gp : 0 < 4*g := by positivity
    have dp : 0 < 3*d := by positivity
    have hp : 0 < 8*g := by positivity
    have hCg := (div_le_iff₀ gp).1 hC
    apply (div_le_div_iff₀ hp dp).2
    have h1 : 0 ≤ arcCount D * d := mul_nonneg (arcCount_nonneg D) hd.le
    have h2 : (Fintype.card V : ℝ) * d^2 = 2 * arcCount D * d := by
      nlinarith only [congrArg (fun t : ℝ => t*d) hm]
    rw [h2] at hCg
    nlinarith only [hCg,h1]
  have hs := (hC'.trans hInner).trans hπ
  linarith only [hs,
    show arcCount D * (1 - 1/(8*g)) = arcCount D - arcCount D/(8*g) by ring]

end QuasiKernelBounds.Forward


