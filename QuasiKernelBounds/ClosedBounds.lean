import QuasiKernelBounds.CoveringFromGrowth
import QuasiKernelBounds.EligibleGrowth
import QuasiKernelBounds.ForwardResult
import QuasiKernelBounds.Pool

set_option autoImplicit false

namespace QuasiKernelBounds

open BorelGraphMission

private theorem exists_poolForwardBound :
    ∃ c d₀ : ℝ, 0 < c ∧ PoolForwardBound c d₀ := by
  obtain ⟨c,d₀,hc,_,hForward⟩ := forwardSetMean
  refine ⟨c,d₀,hc,?_⟩
  unfold PoolForwardBound
  intro n k D label hn hD hLabel hSurj b hb₀ hb
  exact (hForward n k D label hn hD hLabel hSurj b hb₀ hb).2

/-- The eligible-pool estimate. -/
theorem eligiblePool :
    ∃ b₀ : ℕ, ∃ κ : ℝ, 0 < κ ∧
      ∀ (n : ℕ) (D : Digraph (Fin n)), IsOriented D →
        ∀ (X : Finset (Fin n)), (∀ x, Eligible D x → x ∈ X) →
          ∀ (b : ℕ), b₀ ≤ b →
            (∀ x ∈ X, (outNeighborsWithin D X x).card ≤ b) →
            ∃ Q : Finset (Fin n), OutwardQuasiKernel D Q ∧
              (X.card : ℝ) * Real.sqrt (κ * (iterLogFactor (b : ℝ) : ℝ) / (b : ℝ)) ≤
                (((closedOut D Q) ∩ X).card : ℝ) := by
  obtain ⟨c,d₀,hc,hForward⟩ := exists_poolForwardBound
  exact eligiblePool_of_forward hc hForward

/-- A bounded family of quasi-kernels whose closed out-neighborhoods cover the graph. -/
theorem coveringFamily :
    ∃ C : ℝ, 0 < C ∧ ∀ (N n : ℕ), 1 ≤ N → n ≤ N → ∀ D : Digraph (Fin n),
      ∃ (k : ℕ) (Q : Fin k → Finset (Fin n)),
        (k : ℝ) ≤ C * Real.rpow ((N : ℝ) / (iterLogFactor (N : ℝ) : ℝ)) (1 / 3 : ℝ) ∧
        (∀ i, OutwardQuasiKernel D (Q i)) ∧
        ∀ x : Fin n, ∃ i, x ∈ closedOut D (Q i) := by
  obtain ⟨c,d₀,hc,hForward⟩ := exists_poolForwardBound
  exact coveringFamily_of_eligibleGrowth
    (eligibleGrowth_of_pool (eligiblePoolGeneral_of_forward hc hForward))

/-- Theorem 1.1, with the iterated-logarithm improvements for both bounds. -/
theorem iteratedLogarithmBounds :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ D : Digraph (Fin n),
        (∃ Q : Finset (Fin n), OutwardQuasiKernel D Q ∧
          c₁ * Real.rpow (n : ℝ) (2 / 3 : ℝ) *
            Real.rpow (iterLogFactor (n : ℝ) : ℝ) (1 / 3 : ℝ) ≤
            ((closedOut D Q).card : ℝ)) ∧
        (SourceFree D → ∃ Q : Finset (Fin n), OutwardQuasiKernel D Q ∧
          c₂ * Real.rpow (n : ℝ) (3 / 4 : ℝ) *
            Real.rpow (iterLogFactor (n : ℝ) : ℝ) (1 / 4 : ℝ) ≤
            (n : ℝ) - (Q.card : ℝ)) :=
  iteratedLogarithmBounds_of_coveringFamily coveringFamily

end QuasiKernelBounds
