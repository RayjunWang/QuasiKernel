import QuasiKernelBounds.SamplerTournamentOrder
import QuasiKernelBounds.SamplerMinimax
import QuasiKernelBounds.SamplerProductLaw
import Mathlib.Data.Real.Sqrt

set_option autoImplicit false

namespace QuasiKernelBounds

open BorelGraphMission
open scoped BigOperators

/-- A deterministic choice of a forward set for each order of the vertices. -/
abbrev ForwardRule {m : ℕ} (D : Digraph (Fin m)) :=
  (π : Equiv.Perm (Fin m)) → {S : Finset (Fin m) // IsForward D id π S}

noncomputable instance forwardSetFintype {m : ℕ} (D : Digraph (Fin m))
    (π : Equiv.Perm (Fin m)) :
    Fintype {S : Finset (Fin m) // IsForward D id π S} :=
  Fintype.ofFinite _

private theorem forward_singleton {m : ℕ} (D : Digraph (Fin m)) (π : Equiv.Perm (Fin m))
    (x : Fin m) : IsForward D id π {x} := by
  intro a b ha hb hab
  simp only [Finset.mem_singleton] at ha hb
  subst a
  subst b
  exact (D.loopless x hab).elim

private noncomputable def subsetEmbedding {m : ℕ} (S : Finset (Fin m)) :
    Fin S.card ↪ Fin m :=
  (S.orderIsoOfFin rfl).toEquiv.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩

private theorem subsetEmbedding_mem {m : ℕ} (S : Finset (Fin m)) (i : Fin S.card) :
    subsetEmbedding S i ∈ S :=
  ((S.orderIsoOfFin rfl) i).property

private theorem map_forward {m t : ℕ} (D : Digraph (Fin m)) (e : Fin t ↪ Fin m)
    (π : Equiv.Perm (Fin m)) (R : Finset (Fin t))
    (hR : IsForward (pullDigraph D e) id (restrictOrder e π) R) :
    IsForward D id π (R.map e) := by
  intro u v hu hv huv
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hu
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hv
  exact (restrictOrder_lt_iff e π i j).mp (hR hi hj huv)

private theorem log_one_add_le_twice_sqrt (x : ℝ) (hx : 0 ≤ x) :
    Real.log (x + 1) ≤ 2 * Real.sqrt x := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (by positivity : 0 < x + 1))
  rw [Real.log_sqrt (by positivity : 0 ≤ x + 1)] at h
  have hs : Real.sqrt (x + 1) ≤ Real.sqrt x + 1 := by
    have hed : x + 1 ≤ (Real.sqrt x + 1)^2 := by
      nlinarith only [Real.sq_sqrt hx, Real.sqrt_nonneg x]
    calc
      _ ≤ Real.sqrt ((Real.sqrt x + 1)^2) := Real.sqrt_le_sqrt hed
      _ = _ := Real.sqrt_sq (by positivity)
  linarith only [h, hs]

private theorem log_lower_from_sqrt (x y : ℝ) (hx : 0 ≤ x) (hy : Real.sqrt x ≤ y) :
    Real.log (x + 1) / 2 ≤ Real.log (y + 1) := by
  have hy0 : 0 ≤ y := (Real.sqrt_nonneg x).trans hy
  have hh : x + 1 ≤ (y + 1)^2 := by
    have hsq : (Real.sqrt x)^2 ≤ y^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hy) (add_nonneg hy0 (Real.sqrt_nonneg x))]
    nlinarith only [Real.sq_sqrt hx, hsq, hy0]
  have h := Real.log_le_log (by positivity : 0 < x + 1) hh
  rw [Real.log_pow] at h
  norm_num at h
  linarith only [h]

private theorem prob_eq_sum_mem {m : ℕ} (law : FiniteLaw (Fin m)) (S : Finset (Fin m)) :
    law.prob (fun i => i ∈ S) = ∑ i ∈ S, law.mass i := by
  classical
  simp_rw [FiniteLaw.prob, FiniteLaw.mean, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  rw [show Finset.univ.filter (fun i => i ∈ S) = S by ext i; simp]

/-- Every probability distribution of weights has a deterministic response
rule attaining a logarithmic expected fraction of the total weight. -/
theorem exists_weighted_forward_rule {m : ℕ} (hm : 0 < m) (D : Digraph (Fin m))
    (hD : IsTournament D) (law : FiniteLaw (Fin m)) :
    ∃ rule : ForwardRule D,
      Real.log ((m : ℝ) + 1) / (12 * m) ≤
        flatMean (fun π => law.prob (fun x => x ∈ (rule π).val)) := by
  classical
  let a := Real.log ((m : ℝ) + 1) / (12 * m)
  by_cases hh : ∃ x, a ≤ law.mass x
  · obtain ⟨x, hx⟩ := hh
    refine ⟨fun π => ⟨{x}, forward_singleton D π x⟩, ?_⟩
    simp only [flatMean_const, prob_eq_sum_mem, Finset.sum_singleton]
    exact hx
  push_neg at hh
  let S := (Finset.univ : Finset (Fin m)).filter (fun x => 1 / (2 * (m : ℝ)) ≤ law.mass x)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hS (x : Fin m) (hx : x ∈ S) : 1 / (2 * (m : ℝ)) ≤ law.mass x :=
    (Finset.mem_filter.mp hx).2
  have hmass : (1 / 2 : ℝ) ≤ ∑ x ∈ S, law.mass x := by
    have hsum := Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset (Fin m)) (fun x => 1 / (2 * (m : ℝ)) ≤ law.mass x) law.mass
    rw [law.sum_one] at hsum
    have hcomp : (∑ x ∈ Finset.univ.filter (fun x => ¬ 1 / (2 * (m : ℝ)) ≤ law.mass x),
        law.mass x) ≤ 1 / 2 := calc
      _ ≤ ∑ x ∈ Finset.univ.filter (fun x => ¬ 1 / (2 * (m : ℝ)) ≤ law.mass x),
            1 / (2 * (m : ℝ)) := Finset.sum_le_sum fun x hx =>
        (lt_of_not_ge (Finset.mem_filter.mp hx).2).le
      _ ≤ ∑ x : Fin m, 1 / (2 * (m : ℝ)) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intros
        positivity
      _ = _ := by
        simp
        field_simp
    change (∑ x ∈ S, law.mass x) + _ = 1 at hsum
    linarith only [hsum, hcomp]
  have hsa : (1 / 2 : ℝ) ≤ (S.card : ℝ) * a := calc
    _ ≤ ∑ x ∈ S, law.mass x := hmass
    _ ≤ ∑ _x ∈ S, a := Finset.sum_le_sum fun x _ => (hh x).le
    _ = _ := by simp [nsmul_eq_mul]
  have hsqrt : (0 : ℝ) < Real.sqrt m := Real.sqrt_pos.2 hmR
  have ha : a ≤ 1 / (2 * Real.sqrt m) := by
    dsimp [a]
    calc
      _ ≤ (2 * Real.sqrt m) / (12 * (m : ℝ)) :=
        div_le_div_of_nonneg_right (log_one_add_le_twice_sqrt m hmR.le) (by positivity)
      _ = 1 / (6 * Real.sqrt m) := by
        field_simp
        nlinarith only [Real.sq_sqrt hmR.le]
      _ ≤ _ := by
        gcongr
        linarith only [hsqrt]
  have hsize : Real.sqrt m ≤ S.card := by
    have h := hsa.trans (mul_le_mul_of_nonneg_left ha (by positivity : (0:ℝ) ≤ S.card))
    rw [mul_one_div, le_div_iff₀ (by positivity : 0 < (2 * Real.sqrt m))] at h
    linarith only [h]
  let e := subsetEmbedding S
  let D' := pullDigraph D e
  choose R hR hRcard using fun ρ => exists_forwardMaximum D' id ρ
  let rule : ForwardRule D := fun π =>
    ⟨(R (restrictOrder e π)).map e, map_forward D e π _ (hR _)⟩
  refine ⟨rule, ?_⟩
  have hval (π : Equiv.Perm (Fin m)) :
      (1 / (2 * (m : ℝ))) * (forwardMaximum D' id (restrictOrder e π) : ℝ) ≤
          law.prob (fun x => x ∈ (rule π).val) := by
    rw [prob_eq_sum_mem, ← hRcard]
    change (1 / (2 * (m : ℝ))) * (R (restrictOrder e π)).card ≤
      ∑ i ∈ (R (restrictOrder e π)).map e, law.mass i
    rw [Finset.sum_map]
    calc
      _ = ∑ _i ∈ R (restrictOrder e π), 1 / (2 * (m : ℝ)) := by simp [nsmul_eq_mul, mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun i _ => hS _ (subsetEmbedding_mem S i)
  have havg := flatMean_mono hval
  have hmean : flatMean (fun π : Equiv.Perm (Fin m) =>
        (1 / (2 * (m : ℝ))) * (forwardMaximum D' id (restrictOrder e π) : ℝ)) =
      (1 / (2 * (m : ℝ))) * meanForwardSet D' id := by
    rw [flatMean_mul_left, flatMean_restrictOrder e (fun ρ => (forwardMaximum D' id ρ : ℝ))]
    rfl
  rw [hmean] at havg
  have hbound := mean_forward_tournament_log S.card D' (hD.pull e)
  have hlog := log_lower_from_sqrt (m : ℝ) (S.card : ℝ) hmR.le hsize
  apply le_trans _ havg
  apply le_trans _ (mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ (1 / (2 * (m : ℝ)))))
  dsimp [a]
  apply (div_le_iff₀ (by positivity : 0 < (12 * (m : ℝ)))).2
  convert (show Real.log ((m : ℝ) + 1) ≤ 2 * Real.log ((S.card : ℝ) + 1) by
    linarith only [hlog]) using 1
  field_simp
  <;> ring

end QuasiKernelBounds
