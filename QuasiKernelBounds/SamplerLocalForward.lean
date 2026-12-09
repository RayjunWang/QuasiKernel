import QuasiKernelBounds.SamplerTournamentWeights
import QuasiKernelBounds.SamplerThinning

set_option autoImplicit false

namespace QuasiKernelBounds

open BorelGraphMission

/-- The law of a forward set after a given order has been observed. -/
structure LocalForwardSample {m : ℕ} (D : Digraph (Fin m)) (rate : ℝ) where
  law : Equiv.Perm (Fin m) → FiniteLaw (Finset (Fin m))
  supported : ∀ π S, 0 < (law π).mass S → IsForward D id π S
  marginal : ∀ v, FiniteLaw.uniform.mean (fun π => (law π).prob (fun S => v ∈ S)) = rate

private noncomputable def completeTournament {m : ℕ} (D : Digraph (Fin m)) :
    Digraph (Fin m) where
  Arc x y := D.Arc x y ∨ (¬ D.Arc x y ∧ ¬ D.Arc y x ∧ x < y)
  loopless x := by simp [D.loopless]

private theorem completeTournament_isTournament {m : ℕ} (D : Digraph (Fin m))
    (hD : IsOriented D) : IsTournament (completeTournament D) := by
  refine ⟨?_, ?_⟩
  · rintro x y (h | ⟨h, hn, hxy⟩) (h' | ⟨h', hn', hyx⟩)
    · exact hD h h'
    · exact hn' h
    · exact hn h'
    · exact hxy.not_gt hyx
  · intro x y hxy
    by_cases h : D.Arc x y
    · exact Or.inl (Or.inl h)
    by_cases h' : D.Arc y x
    · exact Or.inr (Or.inl h')
    rcases lt_or_gt_of_ne hxy with hlt | hlt
    · exact Or.inl (Or.inr ⟨h, h', hlt⟩)
    · exact Or.inr (Or.inr ⟨h', h, hlt⟩)

private theorem tournament_ordered_sample {m : ℕ} (hm : 0 < m) (D : Digraph (Fin m))
    (hD : IsTournament D) (rate : ℝ) (hrate : 0 ≤ rate)
    (hbound : rate ≤ Real.log ((m : ℝ) + 1) / (12 * m)) :
    Nonempty (LocalForwardSample D rate) := by
  classical
  letI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  letI : Nonempty (ForwardRule D) :=
    ⟨fun π => ⟨∅, by intro v w hv; exact (Finset.notMem_empty v hv).elim⟩⟩
  let u : FiniteLaw (Equiv.Perm (Fin m)) := FiniteLaw.uniform
  let a (v : Fin m) (r : ForwardRule D) : ℝ :=
    u.mean (fun π => if v ∈ (r π).val then 1 else 0)
  obtain ⟨p, hp⟩ := FiniteLaw.exists_mixed_response a rate (by
    intro w
    obtain ⟨r, hr⟩ := exists_weighted_forward_rule hm D hD w
    refine ⟨r, hbound.trans (hr.trans_eq ?_)⟩
    change flatMean (fun π => w.prob (fun v => v ∈ (r π).val)) = w.mean (fun v => a v r)
    change (∑ π : Equiv.Perm (Fin m), w.prob (fun v => v ∈ (r π).val)) /
      (Fintype.card (Equiv.Perm (Fin m)) : ℝ) = _
    rw [← FiniteLaw.uniform_mean]
    simp only [FiniteLaw.prob, a, u]
    calc
      _ = u.mean (fun π => w.mean (fun v => if v ∈ (r π).val then (1 : ℝ) else 0)) := by
        apply FiniteLaw.mean_congr
        intro π _
        apply FiniteLaw.mean_congr
        intro v _
        by_cases hv : v ∈ (r π).val <;> simp [hv]
      _ = _ := (w.mean_comm u (fun v π => if v ∈ (r π).val then (1 : ℝ) else 0)).symm)
  let raw (v : Fin m) := p.mean (a v)
  have hraw (v : Fin m) :
      FiniteLaw.uniform.mean (fun π => p.prob (fun r => v ∈ (r π).val)) = raw v := by
    simp only [FiniteLaw.prob, raw, a, u]
    calc
      _ = u.mean (fun π => p.mean (fun r => if v ∈ (r π).val then (1 : ℝ) else 0)) := by
        apply FiniteLaw.mean_congr
        intro π _
        apply FiniteLaw.mean_congr
        intro r _
        by_cases hv : v ∈ (r π).val <;> simp [hv]
      _ = _ := (p.mean_comm u (fun r π => if v ∈ (r π).val then (1 : ℝ) else 0)).symm
  let keep (v : Fin m) := rate / raw v
  have hk (v : Fin m) : 0 ≤ keep v ∧ keep v ≤ 1 ∧ keep v * raw v = rate :=
    FiniteLaw.ratio_mul_eq_of_le hrate (hp v)
  let picked (π : Equiv.Perm (Fin m)) (r : ForwardRule D) := (r π).val
  let base := p.thinning keep (fun v => (hk v).1) (fun v => (hk v).2.1)
  let law (π : Equiv.Perm (Fin m)) := base.map (FiniteLaw.thinned (picked π))
  refine ⟨⟨law, ?_, ?_⟩⟩
  · intro π S hpos
    by_contra hn
    have he : (law π).prob (fun S => ¬ IsForward D id π S) = 0 := by
      rw [FiniteLaw.prob_map]
      have hz (ω : (Σ _ : ForwardRule D, Fin m → Bool)) :
          IsForward D id π (FiniteLaw.thinned (picked π) ω) := by
        intro x y hx hy hxy
        exact (ω.1 π).property
          (FiniteLaw.thinned_subset _ _ hx) (FiniteLaw.thinned_subset _ _ hy) hxy
      rw [base.prob_congr (q := fun _ => False) (fun ω _ => by simp [hz ω])]
      exact FiniteLaw.prob_false _
    exact hpos.not_ge ((FiniteLaw.mass_le_prob_of_mem (law π) _ S hn).trans_eq he)
  · intro v
    have he (π : Equiv.Perm (Fin m)) : (law π).prob (fun S => v ∈ S) =
        keep v * p.prob (fun r => v ∈ (r π).val) := by
      rw [FiniteLaw.prob_map]
      simpa only [true_and] using
        p.prob_thinning_one keep (fun x => (hk x).1) (fun x => (hk x).2.1)
          (picked π) v (fun _ => True)
    simp_rw [he]
    rw [FiniteLaw.mean_mul_left, hraw]
    exact (hk v).2.2

/-- Uniformly random vertex orders support a random forward-set rule with
any common marginal up to the logarithmic tournament bound. -/
theorem exists_local_forward_sample {m : ℕ} (hm : 0 < m) (D : Digraph (Fin m))
    (hD : IsOriented D) (rate : ℝ) (hrate : 0 ≤ rate)
    (hbound : rate ≤ Real.log ((m : ℝ) + 1) / (12 * m)) :
    Nonempty (LocalForwardSample D rate) := by
  obtain ⟨sample⟩ := tournament_ordered_sample hm (completeTournament D)
    (completeTournament_isTournament D hD) rate hrate hbound
  refine ⟨⟨sample.law, ?_, sample.marginal⟩⟩
  intro π S hs x y hx hy hArc
  exact sample.supported π S hs hx hy (Or.inl hArc)

end QuasiKernelBounds


