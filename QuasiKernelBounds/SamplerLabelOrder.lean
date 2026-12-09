import QuasiKernelBounds.SamplerLocalForward
import QuasiKernelBounds.SamplerTrim
import QuasiKernelBounds.SamplerProductMean

set_option autoImplicit false

namespace QuasiKernelBounds

open BorelGraphMission FiniteLaw
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- Forward sampling in a prescribed set whose labels are distinct. -/
structure LabelOrderedSample {n k : ℕ} (D : Digraph (Fin n)) (label : Fin n → Fin k)
    (S : Finset (Fin n)) (rate : ℝ) where
  law : Equiv.Perm (Fin k) → FiniteLaw (Finset (Fin n))
  supported : ∀ π A, 0 < (law π).mass A → A ⊆ S ∧ IsForward D label π A
  marginal : ∀ x, uniform.mean (fun π => (law π).prob (fun A => x ∈ A)) =
    if x ∈ S then rate else 0

theorem exists_label_ordered_sample {n k : ℕ} (D : Digraph (Fin n)) (hD : IsOriented D)
    (label : Fin n → Fin k) (S : Finset (Fin n)) (hS : Set.InjOn label S) (rate : ℝ)
    (hrate : 0 ≤ rate)
    (hbound : 0 < S.card → rate ≤ Real.log ((S.card : ℝ) + 1) / (12 * (S.card : ℝ))) :
    Nonempty (LabelOrderedSample D label S rate) := by
  classical
  by_cases he : S = ∅
  · subst S
    let emptyLaw : FiniteLaw (Finset (Fin n)) := (uniform : FiniteLaw Unit).map (fun _ => ∅)
    refine ⟨⟨fun _ => emptyLaw, ?_, ?_⟩⟩
    · intro π A hA
      have heA : A = ∅ := by
        by_contra hne
        have hz : emptyLaw.prob (fun T => T ≠ ∅) = 0 := by
          rw [prob_map]
          simp only [ne_self_iff_false, prob_false]
        exact hA.not_ge ((mass_le_prob_of_mem emptyLaw _ A hne).trans_eq hz)
      subst A
      refine ⟨Finset.Subset.rfl, ?_⟩
      intro x y hx
      exact (Finset.notMem_empty x hx).elim
    · intro x
      simp only [emptyLaw, prob_map, Finset.notMem_empty, prob_false, mean_const, if_false]
  have hp : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
  let e₀ : Fin S.card ≃ S :=
    (Fintype.equivOfCardEq (by simp : Fintype.card (Fin S.card) = Fintype.card S))
  let e : Fin S.card ↪ Fin n := e₀.toEmbedding.trans (Function.Embedding.subtype _)
  let f : Fin S.card ↪ Fin k := ⟨label ∘ e, fun i j h => e.injective <|
    hS (e₀ i).property (e₀ j).property h⟩
  let G := pullDigraph D e
  have hG : IsOriented G := by intro i j hij hji; exact hD hij hji
  obtain ⟨Q⟩ := exists_local_forward_sample hp G hG rate hrate (hbound hp)
  let L (π : Equiv.Perm (Fin k)) :=
    (Q.law (restrictOrder f π)).map (Finset.map e)
  refine ⟨⟨L, ?_, ?_⟩⟩
  · intro π A hA
    have hpred : ∃ B, 0 < (Q.law (restrictOrder f π)).mass B ∧ B.map e = A := by
      by_contra hn
      have hz : (L π).prob (fun T => T = A) = 0 := by
        rw [prob_map]
        rw [← prob_false (Q.law (restrictOrder f π))]
        apply prob_congr
        intro B hB
        exact ⟨fun hEq => hn ⟨B,hB,hEq⟩, False.elim⟩
      have hh := mass_le_prob_of_mem (L π) (fun T => T = A) A rfl
      linarith
    obtain ⟨B,hB,rfl⟩ := hpred
    refine ⟨?_, ?_⟩
    · intro v hv
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hv
      exact (e₀ i).property
    · intro v w hv hw hArc
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hv
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hw
      exact (restrictOrder_lt_iff f π i j).1 (Q.supported _ _ hB hi hj hArc)
  · intro x
    by_cases hx : x ∈ S
    · obtain ⟨i,hi⟩ : ∃ i, e i = x :=
        ⟨e₀.symm ⟨x,hx⟩, by simp [e]⟩
      subst x
      have hiS : e i ∈ S := (e₀ i).property
      simp only [hiS, if_true, L, prob_map, Finset.mem_map', FiniteLaw.uniform_mean]
      change flatMean (fun π => (Q.law (restrictOrder f π)).prob (fun A => i ∈ A)) = rate
      rw [flatMean_restrictOrder f (fun π => (Q.law π).prob (fun A => i ∈ A))]
      simpa only [FiniteLaw.uniform_mean, flatMean] using Q.marginal i
    · simp only [hx, if_false, L, prob_map]
      calc
        _ = uniform.mean (fun _ : Equiv.Perm (Fin k) => (0 : ℝ)) := by
          apply mean_congr
          intro π _
          rw [← prob_false (Q.law (restrictOrder f π))]
          apply prob_congr
          intro A _
          refine ⟨?_, False.elim⟩
          intro h
          obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp h
          exact hx (e₀ i).property
        _ = _ := mean_const _ _

end QuasiKernelBounds


