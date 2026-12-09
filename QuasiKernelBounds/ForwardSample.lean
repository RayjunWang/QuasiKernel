import QuasiKernelBounds.ForwardPartition
import QuasiKernelBounds.SamplerInterface

open scoped BigOperators Finset

namespace QuasiKernelBounds.Forward

open BorelGraphMission

section Counts

variable {V : Type*} [Fintype V]

private noncomputable def edgeSet (D : Digraph V) : Finset (V × V) := by
  classical
  exact Finset.univ.filter fun e => D.Arc e.1 e.2

private lemma mem_edgeSet (D : Digraph V) (e : V × V) :
    e ∈ edgeSet D ↔ D.Arc e.1 e.2 := by
  classical
  simp [edgeSet]

private noncomputable def edgesOn [DecidableEq V] (D : Digraph V) (S : Finset V) :
    Finset (V × V) :=
  (edgeSet D).filter (fun e => e.1 ∈ S ∧ e.2 ∈ S)

private lemma arcsIn_edgeSet [DecidableEq V] (D : Digraph V) (S : Finset V) :
    arcsIn D S = ((edgesOn D S).card : ℝ) := by
  classical
  unfold arcsIn arcsBetween edgesOn
  rw [← Finset.sum_product (f := fun (e : V × V) => arcBit D e.1 e.2)]
  rw [Finset.natCast_card_filter]
  calc
    _ = ∑ e ∈ Finset.univ, if e ∈ S ×ˢ S then arcBit D e.1 e.2 else 0 :=
      by
        rw [← Finset.sum_filter]
        have he : Finset.univ.filter (fun e => e ∈ S ×ˢ S) = S ×ˢ S := by
          ext e
          simp
        rw [he]
    _ = _ := by
      rw [edgeSet, Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases harc : D.Arc e.1 e.2 <;>
        by_cases hs : e.1 ∈ S ∧ e.2 ∈ S <;>
        simp [arcBit, Finset.mem_product, harc, hs]

private lemma arcCount_edgeSet (D : Digraph V) :
    arcCount D = ((edgeSet D).card : ℝ) := by
  classical
  rw [arcCount, arcsIn_edgeSet]
  simp [edgesOn]

private lemma edgeSet_mono (G D : Digraph V) (h : ∀ x y, G.Arc x y → D.Arc x y) :
    edgeSet G ⊆ edgeSet D := by
  intro e he
  exact (mem_edgeSet D e).2 (h _ _ ((mem_edgeSet G e).1 he))

private lemma mean_card_filter {Ω : Type*} [Fintype Ω] (law : FiniteLaw Ω)
    (S : Finset V) (p : Ω → V → Prop) [∀ ω x, Decidable (p ω x)] :
    law.mean (fun ω => ((S.filter (p ω)).card : ℝ)) = ∑ x ∈ S, law.prob (fun ω => p ω x) := by
  classical
  simp_rw [Finset.natCast_card_filter]
  rw [law.mean_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact law.mean_congr (fun ω _ => by by_cases he : p ω x <;> simp [FiniteLaw.prob, he])

end Counts

section Sample

variable {n k c : ℕ} {D : Digraph (Fin n)} {classOf : Fin n → Fin c}
  {lab : Fin n → Fin k} {q eta xi : ℝ}
  (A : SamplerData D classOf lab q eta xi)

private abbrev cross : Digraph (Fin n) := crossGraph D classOf

private noncomputable def badEdges (ω : A.Outcome) : Finset (Fin n × Fin n) := by
  classical
  exact (edgeSet (cross (D := D) (classOf := classOf))).filter fun e =>
    e.1 ∈ A.selected ω ∧ e.2 ∈ A.selected ω ∧ A.block ω (lab e.1) = A.block ω (lab e.2)

private noncomputable def badVertices (ω : A.Outcome) : Finset (Fin n) :=
  (badEdges A ω).image Prod.fst ∪ (badEdges A ω).image Prod.snd

private noncomputable def remaining (ω : A.Outcome) : Finset (Fin n) :=
  A.selected ω \ badVertices A ω

private lemma remaining_subset (ω : A.Outcome) : remaining A ω ⊆ A.selected ω :=
  Finset.sdiff_subset

private lemma card_badVertices_le (ω : A.Outcome) :
    (badVertices A ω).card ≤ 2*(badEdges A ω).card := by
  unfold badVertices
  have h := Finset.card_union_le ((badEdges A ω).image Prod.fst) ((badEdges A ω).image Prod.snd)
  have h₁ := Finset.card_image_le (s := badEdges A ω) (f := Prod.fst)
  have h₂ := Finset.card_image_le (s := badEdges A ω) (f := Prod.snd)
  omega

private lemma remaining_label_proper (ω : A.Outcome) :
    ProperLabeling ((cross (D := D) (classOf := classOf)).induce (remaining A ω : Set (Fin n)))
      (fun x => A.block ω (lab x)) := by
  intro x y hxy hblock
  have he : (x.val,y.val) ∈ badEdges A ω := by
    apply Finset.mem_filter.mpr
    exact ⟨(mem_edgeSet _ _).2 hxy,
      remaining_subset A ω x.property, remaining_subset A ω y.property, hblock⟩
  have hx : x.val ∈ badVertices A ω := Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨(x.val,y.val),he,rfl⟩)
  exact (Finset.mem_sdiff.mp x.property).2 hx

private lemma expected_selected_card :
    letI := A.finiteOutcome
    A.law.mean (fun ω => ((A.selected ω).card : ℝ)) = q*(n : ℝ) := by
  classical
  letI := A.finiteOutcome
  have hs (ω : A.Outcome) : A.selected ω = Finset.univ.filter (fun x => x ∈ A.selected ω) := by
    ext x
    simp
  calc
    _ = A.law.mean (fun ω => (((Finset.univ : Finset (Fin n)).filter
        (fun x => x ∈ A.selected ω)).card : ℝ)) := A.law.mean_congr (fun ω _ => by rw [← hs ω])
    _ = _ := by
      rw [mean_card_filter]
      simp only [A.marginal, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

private lemma expected_selected_edges (hlab : ProperLabeling D lab) :
    letI := A.finiteOutcome
    A.law.mean (fun ω => arcsIn (cross (D := D) (classOf := classOf)) (A.selected ω)) ≤
      (1+eta)*q^2*arcCount (cross (D := D) (classOf := classOf)) := by
  classical
  letI := A.finiteOutcome
  simp_rw [arcsIn_edgeSet, edgesOn]
  rw [mean_card_filter, arcCount_edgeSet]
  calc
    _ ≤ ∑ _e ∈ edgeSet (cross (D := D) (classOf := classOf)), (1+eta)*q^2 := by
      refine Finset.sum_le_sum fun e he => ?_
      have hh := (mem_edgeSet (cross (D := D) (classOf := classOf)) e).1 he
      exact A.pair _ _ hh.2 (hlab hh.1)
    _ = _ := by simp [nsmul_eq_mul, mul_comm]

private lemma expected_bad_edges (hlab : ProperLabeling D lab) (hxi : 0 ≤ xi) :
    letI := A.finiteOutcome
    A.law.mean (fun ω => ((badEdges A ω).card : ℝ)) ≤ xi*q^2*arcCount D := by
  classical
  letI := A.finiteOutcome
  unfold badEdges
  rw [mean_card_filter, arcCount_edgeSet]
  calc
    _ ≤ ∑ _e ∈ edgeSet (cross (D := D) (classOf := classOf)), xi*q^2 := by
      refine Finset.sum_le_sum fun e he => ?_
      have hh := (mem_edgeSet (cross (D := D) (classOf := classOf)) e).1 he
      exact A.pair_same_block _ _ hh.2 (hlab hh.1)
    _ = ((edgeSet (cross (D := D) (classOf := classOf))).card : ℝ)*(xi*q^2) := by simp [nsmul_eq_mul]
    _ ≤ _ := by
      rw [mul_comm]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact_mod_cast Finset.card_le_card (edgeSet_mono (cross (D := D) (classOf := classOf)) D
        (fun _ _ h => h.1))

private lemma expected_remaining_card (hlab : ProperLabeling D lab) (hxi : 0 ≤ xi) :
    letI := A.finiteOutcome
    q*n - 2*(xi*q^2*arcCount D) ≤ A.law.mean (fun ω => ((remaining A ω).card : ℝ)) ∧
      A.law.mean (fun ω => ((remaining A ω).card : ℝ)) ≤ q*n := by
  classical
  letI := A.finiteOutcome
  constructor
  · have hcard (ω : A.Outcome) :
        ((A.selected ω).card : ℝ) - 2*((badEdges A ω).card : ℝ) ≤ (remaining A ω).card := by
      have hc := Finset.card_sdiff_add_card_inter (A.selected ω) (badVertices A ω)
      have hi := Finset.card_le_card (Finset.inter_subset_right : A.selected ω ∩ badVertices A ω ⊆ _)
      have hnat := card_badVertices_le A ω
      have hh : (A.selected ω).card ≤ (remaining A ω).card + 2*(badEdges A ω).card := by
        unfold remaining
        omega
      have hh' : ((A.selected ω).card : ℝ) ≤ (remaining A ω).card + 2*(badEdges A ω).card := by
        exact_mod_cast hh
      linarith
    have h := A.law.mean_mono hcard
    rw [A.law.mean_sub, A.law.mean_mul_left, expected_selected_card A] at h
    have h' := expected_bad_edges A hlab hxi
    linarith only [h,h']
  · rw [← expected_selected_card A]
    exact A.law.mean_mono (fun ω => by exact_mod_cast Finset.card_le_card (remaining_subset A ω))

private lemma expected_remaining_edges (hlab : ProperLabeling D lab) :
    letI := A.finiteOutcome
    A.law.mean (fun ω => arcsIn (cross (D := D) (classOf := classOf)) (remaining A ω)) ≤
      (1+eta)*q^2*arcCount (cross (D := D) (classOf := classOf)) := by
  letI := A.finiteOutcome
  refine (A.law.mean_mono ?_).trans (expected_selected_edges A hlab)
  intro ω
  simp_rw [arcsIn_edgeSet, edgesOn]
  exact_mod_cast Finset.card_le_card (show
    ((edgeSet (cross (D := D) (classOf := classOf))).filter
      (fun e => e.1 ∈ remaining A ω ∧ e.2 ∈ remaining A ω)) ⊆
    ((edgeSet (cross (D := D) (classOf := classOf))).filter
      (fun e => e.1 ∈ A.selected ω ∧ e.2 ∈ A.selected ω)) from by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨h1,h2,h3⟩
    exact Finset.mem_filter.mpr ⟨h1,remaining_subset A ω h2,remaining_subset A ω h3⟩)

private lemma sampled_forward_max_le (ω : A.Outcome) (hω : 0 < @FiniteLaw.mass A.Outcome A.finiteOutcome A.law ω)
    (π : Equiv.Perm (Fin k)) :
    forwardMaximum ((cross (D := D) (classOf := classOf)).induce (remaining A ω : Set (Fin n)))
      (fun x => A.block ω (lab x)) π ≤ forwardMaximum D lab (A.merged ω π) := by
  apply forwardMaximum_map ⟨Subtype.val, Subtype.val_injective⟩
  intro S hS x y hx hy hxy
  obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp hy
  apply (A.merged_lt_iff ω π _ _).2
  by_cases he : classOf x'.val = classOf y'.val
  · exact Or.inr (A.within ω hω _ (remaining_subset A ω x'.property) _
      (remaining_subset A ω y'.property) he hxy)
  · exact Or.inl (hS hx' hy' ⟨hxy, he⟩)

include A in
/-- Convert a sample with controlled cross-class pairs into a lower bound
on the unconditional expectation of the original forward maximum. -/
lemma sampler_forward_mean_bound {g a : ℝ} (hOld : HasForwardBound g a)
    (hg : 0 ≤ g) (ha : 0 < a) (hD : IsOriented D) (hlab : ProperLabeling D lab)
    (hxi : 0 ≤ xi) :
    ∃ j r : ℝ, q*n - 2*(xi*q^2*arcCount D) ≤ j ∧ j ≤ q*n ∧
      0 ≤ r ∧ r ≤ (1+eta)*q^2*arcCount (crossGraph D classOf) ∧
      g*j^2/(2*r+a*j) ≤ meanForwardSet D lab := by
  classical
  letI := A.finiteOutcome
  let R := crossGraph D classOf
  let x : A.Outcome → ℝ := fun ω => (remaining A ω).card
  let m : A.Outcome → ℝ := fun ω => arcsIn R (remaining A ω)
  let z : A.Outcome → ℝ := fun ω => 2*m ω + a*x ω
  let j := A.law.mean x
  let r := A.law.mean m
  have hx0 (ω : A.Outcome) : 0 ≤ x ω := Nat.cast_nonneg _
  have hm0 (ω : A.Outcome) : 0 ≤ m ω := arcsIn_nonneg R _
  have hz0 (ω : A.Outcome) : 0 ≤ z ω := by
    dsimp [z]
    exact add_nonneg (mul_nonneg (by norm_num) (hm0 ω)) (mul_nonneg ha.le (hx0 ω))
  have hzero (ω : A.Outcome) (hz : z ω = 0) : x ω = 0 := by
    have hz' : 2*m ω+a*x ω = 0 := hz
    by_contra! hne
    have hpx := mul_pos ha (lt_of_le_of_ne (hx0 ω) (Ne.symm hne))
    linarith only [hz',hpx,hm0 ω]
  have hzMean : A.law.mean z = 2*r+a*j := by
    dsimp [z,r,j]
    rw [A.law.mean_add, A.law.mean_mul_left, A.law.mean_mul_left]
  have hJensen := A.law.mean_sq_div x z hz0 hzero
  rw [hzMean] at hJensen
  obtain ⟨hJlo,hJhi⟩ := expected_remaining_card A hlab hxi
  refine ⟨j,r,hJlo,hJhi,A.law.mean_nonneg hm0,expected_remaining_edges A hlab,?_⟩
  have hpoint (ω : A.Outcome) (hω : 0 < @FiniteLaw.mass A.Outcome A.finiteOutcome A.law ω) :
      g*(x ω)^2/z ω ≤ (FiniteLaw.uniform : FiniteLaw (Equiv.Perm (Fin k))).mean
        (fun π => (forwardMaximum D lab (A.merged ω π) : ℝ)) := by
    let T : Finset (Fin n) := remaining A ω
    let G := R.induce (T : Set (Fin n))
    letI hT : Fintype (T : Set (Fin n)) := (inferInstance : Fintype (↑T : Type))
    let bl : (↑T : Type) → Fin k := fun y => A.block ω (lab y)
    have hRo := crossGraph_oriented D hD classOf
    have hGo : IsOriented G := fun _ _ hxy hyx => hRo hxy hyx
    have hi : g*(x ω)^2/z ω ≤ meanForwardSet G bl := by
      have he : Fintype.card (T : Set (Fin n)) = T.card := Fintype.card_coe T
      have hh := forward_bound_fintype hOld G bl hGo (remaining_label_proper A ω)
      rw [he] at hh
      simpa only [arcCount_induce, z, m, x, R, T, G, bl] using hh
    refine hi.trans ?_
    rw [FiniteLaw.uniform_mean, mean_def]
    exact flatMean_mono (fun π => by exact_mod_cast sampled_forward_max_le A ω hω π)
  have hw := A.law.mean_le_on_support hpoint
  rw [A.uniform_merged (fun π => (forwardMaximum D lab π : ℝ)), FiniteLaw.uniform_mean] at hw
  change (A.law.mean (fun ω => g*x ω^2/z ω)) ≤ meanForwardSet D lab at hw
  simp_rw [mul_div_assoc, A.law.mean_mul_left] at hw
  calc
    _ = g*(j^2/(2*r+a*j)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hJensen hg).trans hw

end Sample

end QuasiKernelBounds.Forward




