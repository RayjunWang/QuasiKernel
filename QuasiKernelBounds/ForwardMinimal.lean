import QuasiKernelBounds.ForwardPartition
import QuasiKernelBounds.ForwardNumeric

open scoped BigOperators Finset

namespace QuasiKernelBounds.Forward

open BorelGraphMission

lemma quotient_by_degree (g a n d m : ℝ) (hn : 0 < n)
    (h : d*n = 2*m) : g*n^2/(2*m+a*n) = g*n/(d+a) := by
  rw [← h, ← add_mul]
  have hn' : n ≠ 0 := hn.ne'
  rw [mul_comm (d+a) n, pow_two]
  calc
    g*(n*n)/(n*(d+a)) = (n*(g*n))/(n*(d+a)) := by ring_nf
    _ = _ := mul_div_mul_left (g*n) (d+a) hn'

private lemma card_compl_lt {n : ℕ} (S : Finset (Fin n)) (hS : S.Nonempty) :
    Sᶜ.card < n := by
  have h := Finset.card_pos.mpr hS
  have he := Finset.card_add_card_compl S
  simp only [Fintype.card_fin] at he
  omega

private lemma card_compl_diff {n : ℕ} (S : Finset (Fin n)) :
    (n : ℝ) - (Sᶜ.card : ℝ) = (S.card : ℝ) := by
  have he : S.card + Sᶜ.card = n := by simpa using Finset.card_add_card_compl S
  have he' : (S.card : ℝ) + (Sᶜ.card : ℝ) = n := by exact_mod_cast he
  linarith

private lemma local_residual_bound {n k : ℕ} {g a : ℝ}
    (hSmaller : ∀ i < n, ∀ (j : ℕ) (G : Digraph (Fin i)) (lab : Fin i → Fin j),
      IsOriented G → ProperLabeling G lab →
        g*(i : ℝ)^2/(2*arcCount G+a*i) ≤ meanForwardSet G lab)
    (D : Digraph (Fin n)) (lab : Fin n → Fin k)
    (hD : IsOriented D) (hlab : ProperLabeling D lab)
    (S : Finset (Fin n)) (hS : S.Nonempty) :
    g*(Sᶜ.card : ℝ)^2/(2*arcsIn D Sᶜ+a*Sᶜ.card) ≤
      meanForwardSet (D.induce ((Sᶜ : Finset _) : Set _)) (fun x => lab x) := by
  let T : Finset (Fin n) := Sᶜ
  letI hT : Fintype (T : Set (Fin n)) := (inferInstance : Fintype (↑T : Type))
  have he : Fintype.card (T : Set (Fin n)) = T.card := Fintype.card_coe T
  have hc : Fintype.card (T : Set (Fin n)) < n := he.symm ▸ card_compl_lt S hS
  have hh := forward_bound_fin hSmaller (D.induce (T : Set (Fin n))) (fun x => lab x) hc
      (fun _ _ hxy hyx => hD hxy hyx) (fun x y hxy => hlab hxy)
  rwa [he, arcCount_induce] at hh

private noncomputable def deficit {n : ℕ} (D : Digraph (Fin n)) (d : ℝ) (x : Fin n) :=
  max (d - degree D x) 0

private lemma deficit_nonneg {n : ℕ} (D : Digraph (Fin n)) (d : ℝ) (x : Fin n) :
    0 ≤ deficit D d x := le_max_right _ _

private lemma sum_deficit_le {n : ℕ} (D : Digraph (Fin n)) (hD : IsOriented D)
    {d a : ℝ} (ha : 0 ≤ a) (hm : d*(n : ℝ) = 2*arcCount D)
    (hΔ : ∀ x, degree D x ≤ d+a/2) :
    ∑ x : Fin n, deficit D d x ≤ (n : ℝ)*a/2 := by
  have hadd (x : Fin n) :
      deficit D d x = max (degree D x - d) 0 + (d - degree D x) := by
    unfold deficit
    by_cases h : degree D x ≤ d
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h), zero_add]
    · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge h)),
        max_eq_left (sub_nonneg.mpr (le_of_not_ge h))]
      ring
  simp_rw [hadd, Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_degree D hD]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hh : ∑ x : Fin n, max (degree D x - d) 0 ≤ ∑ _x : Fin n, a/2 :=
    Finset.sum_le_sum (fun x _ => max_le (by linarith only [hΔ x]) (by positivity))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
  nlinarith only [hm,hh]

/-- A smallest graph violating the boosted estimate has bounded maximum degree
and many common neighbors summed over its arcs. -/
lemma minimum_violation_structure {n k : ℕ} {g a a' : ℝ}
    (hg : 1 ≤ g) (ha : 1 ≤ a) (hshift : 4*a ≤ a') (hshift₂ : 100*(g+1) ≤ a')
    (hOld : HasForwardBound g a)
    (hSmaller : ∀ i < n, ∀ (j : ℕ) (G : Digraph (Fin i)) (lab : Fin i → Fin j),
      IsOriented G → ProperLabeling G lab →
        (g+stepGain)*(i : ℝ)^2/(2*arcCount G+a'*i) ≤ meanForwardSet G lab)
    (D : Digraph (Fin n)) (lab : Fin n → Fin k)
    (hD : IsOriented D) (hlab : ProperLabeling D lab)
    (hB : meanForwardSet D lab < (g+stepGain)*(n : ℝ)^2/(2*arcCount D+a'*n)) :
    ∃ d : ℝ, 0 < n ∧ d * n = 2*arcCount D ∧ 10000*g < d ∧ a' < d ∧ a' < (2*stepGain/g)*d ∧
      (∀ v, degree D v ≤ d+a'/2) ∧ (∀ v, degree D v+1 ≤ 3*d/2) ∧
      n*d^2/(4*g) < commonCount D := by
  classical
  have hN : 0 < n := by
    by_contra! h
    have hn0 : n = 0 := by omega
    have hm0 : 0 ≤ meanForwardSet D lab := by
      rw [mean_def, ← flatMean_const (Ω := Equiv.Perm (Fin k)) (0 : ℝ)]
      exact flatMean_mono fun _ => Nat.cast_nonneg _
    have hbad : meanForwardSet D lab < 0 := by
      simpa only [hn0, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div] using hB
    exact (not_lt_of_ge hm0) hbad
  have hn : (0 : ℝ) < n := by exact_mod_cast hN
  let d := 2*arcCount D/(n : ℝ)
  have hm : d*(n : ℝ) = 2*arcCount D := div_mul_cancel₀ _ hn.ne'
  have hd : 0 ≤ d := div_nonneg (mul_nonneg (by norm_num) (arcCount_nonneg D)) hn.le
  have ha'p : 0 < a' := by linarith
  have hg'p : 0 < g+stepGain := by linarith [stepGain_pos]
  have hb : meanForwardSet D lab < (g+stepGain)*(n : ℝ)/(d+a') := by
    simpa only [quotient_by_degree _ _ _ _ _ hn hm] using hB
  have hold := hOld n k D lab hD hlab
  rw [quotient_by_degree _ _ _ _ _ hn hm] at hold
  have hDense : g/(d+a) < (g+stepGain)/(d+a') := by
    apply (mul_lt_mul_iff_right₀ (a := (n : ℝ)) hn).1
    calc
      (n : ℝ)*(g/(d+a)) = g*n/(d+a) := by ring
      _ < (g+stepGain)*n/(d+a') := hold.trans_lt hb
      _ = (n : ℝ)*((g+stepGain)/(d+a')) := by ring
  have ⟨hs,hdLarge⟩ := violation_dense hg ha hshift hshift₂ hd hDense
  have hdPos : 0 < d := by linarith
  have hgPos : 0 < g := by linarith
  have hs' : a' < d/2 := by
    have hcoeff : 2*stepGain/g ≤ (1/2 : ℝ) := by
      apply (div_le_iff₀ hgPos).2
      norm_num [stepGain]
      linarith
    linarith only [hs, mul_le_mul_of_nonneg_right hcoeff hd]
  have hbpos : 0 < (g+stepGain)/(d+a')^2 := by positivity
  have hT (S : Finset (Fin n)) :
      (g+stepGain)*(n : ℝ)/(d+a') -
          (g+stepGain)*(Sᶜ.card : ℝ)^2/(2*arcsIn D Sᶜ+a'*Sᶜ.card) ≤
        (g+stepGain)/(d+a')^2 *((2*d+a')*(S.card : ℝ) -
            2*(arcCount D-arcsIn D Sᶜ)) := by
    have ht := quotient_tangent (g+stepGain) a' n d Sᶜ.card (arcsIn D Sᶜ)
      hg'p.le ha'p hd (Nat.cast_nonneg _) (arcsIn_nonneg D _)
    rwa [card_compl_diff S, hm,
      show 2*arcCount D - 2*arcsIn D Sᶜ = 2*(arcCount D-arcsIn D Sᶜ) by ring] at ht
  have hΔ (v : Fin n) : degree D v ≤ d+a'/2 := by
    let S : Finset (Fin n) := {v}
    have hR := local_residual_bound hSmaller D lab hD hlab S (Finset.singleton_nonempty v)
    have hf := mean_induce_le D Sᶜ lab
    have hp := sub_pos.mpr (hR.trans_lt (hf.trans_lt hb))
    have ht := hp.trans_le (hT S)
    have ht' := pos_of_mul_pos_right ht hbpos.le
    change 0 < (2*d+a')*((({v} : Finset (Fin n)).card : ℕ) : ℝ) -
      2*(arcCount D-arcsIn D ({v}ᶜ)) at ht'
    rw [arcs_removed_singleton D hD v] at ht'
    simp only [Finset.card_singleton, Nat.cast_one, mul_one] at ht'
    linarith
  have hΔ' (v : Fin n) : degree D v+1 ≤ 3*d/2 := by linarith only [hΔ v, hs', hdLarge, hg]
  have hdev := sum_deficit_le D hD ha'p.le hm hΔ
  have localBound (v : Fin n) :
      (d+a')^2/(g+stepGain) <
      a'*(closedNeighbors D v).card + 2*(∑ x ∈ closedNeighbors D v, deficit D d x) +
        2*arcsIn D (closedNeighbors D v) := by
    let S := closedNeighbors D v
    have hS : S.Nonempty := ⟨v, mem_own_closedNeighbors D v⟩
    have hT' : ∀ x ∈ Sᶜ, x ≠ v ∧ ¬D.Adj v x := by
      intro x hx
      have hn' : x ∉ S := Finset.mem_compl.mp hx
      refine ⟨fun he => hn' (he ▸ mem_own_closedNeighbors D v), fun he => ?_⟩
      exact hn' ((mem_closedNeighbors D v x).2 (Or.inr he))
    have hR := local_residual_bound hSmaller D lab hD hlab S hS
    have hf := mean_induce_add_one_le D v Sᶜ hT' lab
    have hdif : 1 < (g+stepGain)*(n : ℝ)/(d+a') -
          (g+stepGain)*(Sᶜ.card : ℝ)^2/(2*arcsIn D Sᶜ+a'*Sᶜ.card) := by
      linarith only [add_le_add_right hR 1, hf, hb]
    have h := hdif.trans_le (hT S)
    have h' : (d+a')^2/(g+stepGain) <
        (2*d+a')*(S.card : ℝ) - 2*(arcCount D-arcsIn D Sᶜ) := by
      have h'' : 1 < ((2*d+a')*(S.card : ℝ) - 2*(arcCount D-arcsIn D Sᶜ)) *
          ((g+stepGain)/(d+a')^2) := by rw [mul_comm]; exact h
      have hh := (div_lt_iff₀ hbpos).2 h''
      simpa only [one_div_div] using hh
    rw [arcs_removed D hD] at h'
    have hsum : (d*(S.card : ℝ)) - (∑ x ∈ S, degree D x) ≤ ∑ x ∈ S, deficit D d x := by
      have hs : ∑ x ∈ S, (d-degree D x) ≤ ∑ x ∈ S, deficit D d x :=
        Finset.sum_le_sum (fun x _ => le_max_left _ _)
      simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hs
      nlinarith only [hs]
    change (d+a')^2/(g+stepGain) < a'*(S.card : ℝ) +
      2*(∑ x ∈ S, deficit D d x) + 2*arcsIn D S
    linarith only [h',hsum,
      show (2*d+a')*(S.card : ℝ) = 2*(d*(S.card : ℝ)) + a'*(S.card : ℝ) by ring]
  have hcardSum : (∑ v : Fin n, ((closedNeighbors D v).card : ℝ)) = n*(d+1) := by
    simp_rw [card_closedNeighbors, Finset.sum_add_distrib, sum_degree D hD]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    nlinarith only [hm]
  have hdevSum :
      (∑ v : Fin n, ∑ x ∈ closedNeighbors D v, deficit D d x) ≤ (d+a'/2+1)*(n*a'/2) := by
    rw [sum_closedNeighbors D]
    calc
      _ ≤ ∑ x : Fin n, (d+a'/2+1)*deficit D d x := by
        refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (deficit_nonneg D d x)
        linarith only [hΔ x]
      _ = (d+a'/2+1)*(∑ x : Fin n, deficit D d x) := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hdev (by positivity)
  have hglob := Finset.sum_lt_sum_of_nonempty
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩) (fun v _ => localBound v)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, hcardSum, sum_arcsIn_closedNeighbors D] at hglob
  have hin := mul_le_mul_of_nonneg_left hdevSum (by norm_num : (0 : ℝ) ≤ 2)
  refine ⟨d,hN,hm,hdLarge,by linarith,hs,hΔ,hΔ',?_⟩
  apply common_lower_of_tangent hn hg hdLarge ha'p.le hs
  rw [← hm, ← mul_div_assoc] at hglob
  nlinarith only [hglob,hin]

end QuasiKernelBounds.Forward





