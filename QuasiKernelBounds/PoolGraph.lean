import Definitions.Def_QuasiKernelBoundsForward
import QuasiKernelBounds.PoolSampling

set_option autoImplicit false

namespace QuasiKernelBounds

open BorelGraphMission
open scoped BigOperators
open BernoulliSample

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- The directed arcs with both endpoints in the pool. -/
noncomputable def poolArcs (D : Digraph V) (X : Finset V) : Finset (V × V) := by
  classical
  exact (X ×ˢ X).filter fun xy => D.Arc xy.1 xy.2

omit [Fintype V] [DecidableEq V] in
@[simp] theorem mem_poolArcs (D : Digraph V) (X : Finset V) (xy : V × V) :
    xy ∈ poolArcs D X ↔ (xy.1 ∈ X ∧ xy.2 ∈ X) ∧ D.Arc xy.1 xy.2 := by
  classical
  simp [poolArcs]

omit [Fintype V] in
theorem poolArcs_card_le (D : Digraph V) (X : Finset V) (b : ℕ)
    (hD : ∀ x ∈ X, (outNeighborsWithin D X x).card ≤ b) :
    (poolArcs D X).card ≤ b * X.card := by
  classical
  let fiber (x : V) := (outNeighborsWithin D X x).map
    { toFun := fun y => (x, y), inj' := fun _ _ h => congrArg Prod.snd h }
  have hFib : poolArcs D X = X.biUnion fiber := by
    ext ⟨x,y⟩
    constructor
    · intro h
      obtain ⟨⟨hx, hy⟩, hxy⟩ := (mem_poolArcs D X (x,y)).mp h
      apply Finset.mem_biUnion.mpr
      refine ⟨x, hx, Finset.mem_map.mpr ⟨y, ?_, rfl⟩⟩
      simp [outNeighborsWithin, hy, hxy]
    · intro h
      obtain ⟨v,hv,hmem⟩ := Finset.mem_biUnion.mp h
      obtain ⟨u,hu,hvu⟩ := Finset.mem_map.mp hmem
      have hx : v = x := congrArg Prod.fst hvu
      have hy : u = y := congrArg Prod.snd hvu
      subst v
      subst u
      have h' : y ∈ X ∧ D.Arc x y := by simpa [outNeighborsWithin] using hu
      exact (mem_poolArcs D X (x,y)).mpr ⟨⟨hv,h'.1⟩,h'.2⟩
  rw [hFib]
  calc
    _ ≤ ∑ x ∈ X, (fiber x).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ X, b := Finset.sum_le_sum (fun x hx => by simpa [fiber] using hD x hx)
    _ = b * X.card := by simp [mul_comm]

theorem expect_poolArcs_sample (p : ℝ) (D : Digraph V) (X : Finset V) :
    expect p (fun seed => ((poolArcs D (sample X seed)).card : ℝ)) =
      p ^ 2 * (poolArcs D X).card := by
  classical
  have hCard (seed : V → Bool) :
      ((poolArcs D (sample X seed)).card : ℝ) =
        ∑ xy ∈ poolArcs D X,
          if seed xy.1 = true ∧ seed xy.2 = true then 1 else 0 := by
    rw [Finset.sum_boole]
    have hFilter : poolArcs D (sample X seed) = (poolArcs D X).filter
        (fun xy => seed xy.1 = true ∧ seed xy.2 = true) := by
      ext ⟨x,y⟩
      simp only [mem_poolArcs, mem_sample, Finset.mem_filter]
      tauto
    rw [hFilter]
  simp_rw [hCard, expect_sum]
  calc
    _ = ∑ _xy ∈ poolArcs D X, p ^ 2 := by
      apply Finset.sum_congr rfl
      intro xy hxy
      have hne : xy.1 ≠ xy.2 := by
        intro he
        have hArc := ((mem_poolArcs D X xy).mp hxy).2
        rw [← he] at hArc
        exact D.loopless xy.1 hArc
      have h2 : ({xy.1,xy.2} : Finset V).card = 2 := by
        simp [hne]
      have hEvent :
          (fun seed : V → Bool => (seed xy.1 = true ∧ seed xy.2 = true)) =
            (fun seed => ∀ x ∈ ({xy.1,xy.2} : Finset V), seed x = true) := by
        funext seed
        apply propext
        simp
      simpa [prob, h2, ← hEvent] using prob_contains p ({xy.1,xy.2} : Finset V)
    _ = p ^ 2 * (poolArcs D X).card := by simp [mul_comm]

/-- A linear payoff chooses one sample that is large, sparse, and outside the bad event. -/
theorem choose_sparse_sample {p b : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1) (hb : 0 < b)
    (D : Digraph V) (X : Finset V) (hX : X.Nonempty)
    (hArcs : ((poolArcs D X).card : ℝ) ≤ b * X.card)
    (Bad : (V → Bool) → Prop) (hBad : prob p Bad ≤ p / 4) :
    ∃ seed, ¬ Bad seed ∧ p * X.card / 2 ≤ ((sample X seed).card : ℝ) ∧
      ((poolArcs D (sample X seed)).card : ℝ) ≤ 4 * p * b * (sample X seed).card := by
  classical
  let score (seed : V → Bool) : ℝ :=
    ((sample X seed).card : ℝ) - (poolArcs D (sample X seed)).card / (4 * p * b) -
      (X.card : ℝ) * (if Bad seed then 1 else 0)
  have hb' : 0 < 4 * p * b := by positivity
  have hX' : (0 : ℝ) < X.card := by exact_mod_cast Finset.card_pos.mpr hX
  have hBoundArcs :
      p ^ 2 * ((poolArcs D X).card : ℝ) / (4 * p * b) ≤ p * X.card / 4 := by
    apply (div_le_iff₀ hb').2
    calc
      _ ≤ p ^ 2 * (b * X.card) := by gcongr
      _ = _ := by ring
  have hScore : p * X.card / 2 ≤ expect p score := by
    unfold score
    rw [expect_sub, expect_sub, expect_div, expect_card_sample, expect_poolArcs_sample, expect_scale]
    change p * X.card / 2 ≤
      p * X.card - p^2 * (poolArcs D X).card / (4*p*b) - (X.card : ℝ) * prob p Bad
    have h := mul_le_mul_of_nonneg_left hBad hX'.le
    linarith
  obtain ⟨seed, hs⟩ := exists_ge_expect hp.le hp₁ score
  have hs' := hScore.trans hs
  have hNonneg : 0 ≤ ((poolArcs D (sample X seed)).card : ℝ) / (4*p*b) := by positivity
  have hLe : ((sample X seed).card : ℝ) ≤ X.card := by
    exact_mod_cast Finset.card_le_card (sample_subset X seed)
  have hClear : ¬ Bad seed := by
    intro h
    simp [score, h] at hs'
    nlinarith [mul_pos hp hX']
  refine ⟨seed,hClear,?_ ,?_⟩
  · simp [score, hClear] at hs'
    linarith
  · simp [score, hClear] at hs'
    rw [mul_comm (4 * p * b)]
    apply (div_le_iff₀ hb').mp
    nlinarith [mul_pos hp hX']

end QuasiKernelBounds
