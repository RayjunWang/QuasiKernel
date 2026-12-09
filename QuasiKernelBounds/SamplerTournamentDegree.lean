import QuasiKernelBounds.ForwardOrder
import Mathlib.Data.Prod.Lex
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false

namespace QuasiKernelBounds

open BorelGraphMission
open scoped BigOperators

/-- A tournament has exactly one of the two possible arcs at each pair of
distinct vertices. -/
def IsTournament {V : Type*} (D : Digraph V) : Prop :=
  IsOriented D ∧ ∀ ⦃x y : V⦄, x ≠ y → D.Adj x y

noncomputable def outDegree {V : Type*} [Fintype V] (D : Digraph V) (x : V) : ℕ := by
  classical
  exact (outNeighborsWithin D Finset.univ x).card

lemma outDegree_le {V : Type*} [Fintype V] (D : Digraph V) (x : V) :
    outDegree D x < Fintype.card V := by
  classical
  change (Finset.univ.filter (D.Arc x)).card < Fintype.card V
  rw [← Finset.card_univ]
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
  intro h
  have hx : x ∈ Finset.univ.filter (D.Arc x) := by rw [h]; exact Finset.mem_univ x
  exact D.loopless x (Finset.mem_filter.mp hx).2

private lemma twice_sum_subdegree {V : Type*} (D : Digraph V) (hD : IsTournament D)
    (S : Finset V) :
    2 * (∑ x ∈ S, (outNeighborsWithin D S x).card) = S.card * S.card - S.card := by
  classical
  let A := S.offDiag.filter (fun z => D.Arc z.1 z.2)
  let B := S.offDiag.filter (fun z => ¬ D.Arc z.1 z.2)
  have hcards : A.card + B.card = S.card * S.card - S.card := by
    rw [← Finset.offDiag_card]
    exact Finset.card_filter_add_card_filter_not _
  have hswap : A.map (Equiv.prodComm V V).toEmbedding = B := by
    ext z
    obtain ⟨x, y⟩ := z
    simp only [A, B, Finset.mem_map, Finset.mem_filter, Finset.mem_offDiag,
      Equiv.coe_toEmbedding, Equiv.prodComm_apply, Prod.swap_prod_mk, Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨a, b, ⟨⟨ha, hb, hab⟩, hArc⟩, hb', ha'⟩
      subst a
      subst b
      exact ⟨⟨hb, ha, hab.symm⟩, hD.1 hArc⟩
    · rintro ⟨⟨hx, hy, hxy⟩, hn⟩
      exact ⟨y, x, ⟨⟨hy, hx, hxy.symm⟩, (hD.2 hxy).resolve_left hn⟩, rfl, rfl⟩
  have hsame : A.card = B.card := by rw [← hswap, Finset.card_map]
  have hfib (x : V) (hx : x ∈ S) :
      (A.filter (fun z => z.1 = x)).card = (outNeighborsWithin D S x).card := by
    let e : V ↪ V × V := ⟨fun y => (x, y), fun a b h => congrArg Prod.snd h⟩
    have he : (outNeighborsWithin D S x).map e = A.filter (fun z => z.1 = x) := by
      ext z
      obtain ⟨u, v⟩ := z
      simp only [A, outNeighborsWithin, Finset.mem_map, Finset.mem_filter, Finset.mem_offDiag,
        e, Function.Embedding.coeFn_mk, Prod.mk.injEq]
      constructor
      · rintro ⟨y, ⟨hy, ha⟩, rfl, rfl⟩
        exact ⟨⟨⟨hx, hy, fun h => D.loopless x (h ▸ ha)⟩, ha⟩, rfl⟩
      · rintro ⟨⟨⟨_, hv, _⟩, ha⟩, rfl⟩
        exact ⟨v, ⟨hv, ha⟩, rfl, rfl⟩
    rw [← he, Finset.card_map]
  have hA : A.card = ∑ x ∈ S, (outNeighborsWithin D S x).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := S) (s := A)
      (by intro z hz; exact (Finset.mem_offDiag.mp (Finset.mem_filter.mp hz).1).1)]
    exact Finset.sum_congr rfl hfib
  omega

private theorem subset_card_le_of_outdegree {V : Type*} [Fintype V] (D : Digraph V)
    (hD : IsTournament D) (S : Finset V) (d : ℕ)
    (hdegree : ∀ x ∈ S, outDegree D x ≤ d) (hne : S.Nonempty) :
    S.card - 1 ≤ 2 * d := by
  classical
  have hb : (∑ x ∈ S, (outNeighborsWithin D S x).card) ≤ S.card * d := by
    calc
      _ ≤ ∑ x ∈ S, d := Finset.sum_le_sum fun x hx => (Finset.card_le_card
          (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans (hdegree x hx)
      _ = _ := by simp
  have h := twice_sum_subdegree D hD S
  have h' : (S.card - 1) * S.card ≤ (2 * d) * S.card := by
    rw [Nat.sub_mul, one_mul, ← h]
    calc
      _ ≤ 2 * (S.card * d) := Nat.mul_le_mul_left 2 hb
      _ = _ := by ac_rfl
  exact Nat.le_of_mul_le_mul_right h' hne.card_pos

private noncomputable def degreeRank {m : ℕ} (D : Digraph (Fin m)) : Equiv.Perm (Fin m) :=
  rankEmbedding (α := ℕ ×ₗ Fin m)
    ⟨fun x => toLex (outDegree D x, x),
      fun _ _ h => congrArg (fun a : ℕ ×ₗ Fin m => (ofLex a).2) h⟩

private theorem degreeRank_le_twice {m : ℕ} (D : Digraph (Fin m)) (hD : IsTournament D)
    (v : Fin m) : (degreeRank D v).val ≤ 2 * outDegree D v := by
  classical
  let r := degreeRank D
  let S := (Finset.Iic (r v)).map r.symm.toEmbedding
  have hS (x : Fin m) : x ∈ S ↔ r x ≤ r v := by
    simp [S, Finset.mem_map_equiv]
  have hcard : S.card = (r v).val + 1 := by
    simp [S, Fin.card_Iic]
  have hv : v ∈ S := (hS v).mpr le_rfl
  have hlo (x : Fin m) (hx : x ∈ S) : outDegree D x ≤ outDegree D v := by
    by_contra h
    have hvx : r v < r x := by
      apply (rankEmbedding_lt_iff _ _ _).2
      exact Prod.Lex.left _ _ (lt_of_not_ge h)
    exact hvx.not_ge ((hS x).mp hx)
  have hc := subset_card_le_of_outdegree D hD S (outDegree D v) hlo ⟨v, hv⟩
  rw [hcard] at hc
  change (r v).val ≤ 2 * outDegree D v
  omega

private lemma sum_log_range_lower (m : ℕ) :
    (m : ℝ) * (Real.log m - 1) ≤ ∑ i ∈ Finset.range m, Real.log (i + 1) := by
  induction m with
  | zero => simp
  | succ m hm =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    rcases m with _ | m
    · simp
    · have hp : (0 : ℝ) < (m + 1 : ℕ) := by positivity
      have hq : (0 : ℝ) < (m + 1 : ℕ) + 1 := by positivity
      have hh := Real.log_le_sub_one_of_pos (div_pos hq hp)
      rw [Real.log_div hq.ne' hp.ne'] at hh
      have hd : ((m + 1 : ℕ) + 1 : ℝ) / (m + 1 : ℕ) - 1 = 1 / (m + 1 : ℕ) := by
        field_simp
        <;> ring
      rw [hd] at hh
      have hh' : (↑(m + 1 : ℕ) : ℝ) *
          (Real.log ((m + 1 : ℕ) + 1) - Real.log (m + 1 : ℕ)) ≤ 1 := by
        calc
          _ ≤ ((m + 1 : ℕ) : ℝ) * (1 / (m + 1 : ℕ)) := mul_le_mul_of_nonneg_left hh hp.le
          _ = 1 := by field_simp
      linarith only [hm, hh']

theorem avg_log_outdegree {m : ℕ} (hm : 0 < m) (D : Digraph (Fin m)) (hD : IsTournament D) :
    Real.log ((m : ℝ) + 1) - 3 ≤ flatMean (fun v => Real.log ((outDegree D v : ℝ) + 1)) := by
  classical
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have ha : flatMean (fun i : Fin m => Real.log ((i.val : ℝ) + 1)) ≥ Real.log m - 1 := by
    unfold flatMean
    rw [Fintype.card_fin]
    apply (le_div_iff₀ hmR).2
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => Real.log ((i : ℝ) + 1))]
    simpa [mul_comm] using sum_log_range_lower m
  have hcomp (v : Fin m) :
      Real.log (((degreeRank D v).val : ℝ) + 1) - Real.log 2 ≤
        Real.log ((outDegree D v : ℝ) + 1) := by
    rw [← Real.log_div (by positivity) (by norm_num)]
    apply Real.log_le_log (by positivity)
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).2
    have h := degreeRank_le_twice D hD v
    have h' : ((degreeRank D v).val : ℝ) ≤ 2 * (outDegree D v : ℝ) := by exact_mod_cast h
    linarith only [h']
  have havg := flatMean_mono hcomp
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  simp_rw [sub_eq_add_neg] at havg
  rw [flatMean_add_const, flatMean_equiv (degreeRank D)
    (fun i : Fin m => Real.log ((i.val : ℝ) + 1))] at havg
  have hshift : Real.log ((m : ℝ) + 1) ≤ Real.log m + Real.log 2 := by
    rw [← Real.log_mul hmR.ne' (by norm_num : (2:ℝ) ≠ 0)]
    apply Real.log_le_log (by positivity)
    have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith only [h1]
  linarith only [havg, ha, hshift, hlog2]

end QuasiKernelBounds
