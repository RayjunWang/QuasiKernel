import QuasiKernelBounds.ForwardTheorem
import QuasiKernelBounds.Sampler

set_option autoImplicit false

namespace QuasiKernelBounds

open BorelGraphMission

/-- The mean size of a largest forward set, and the resulting acyclic-set bound. -/
theorem forwardSetMean :
    ∃ c d₀ : ℝ, 0 < c ∧ 0 < d₀ ∧
      ∀ (n k : ℕ) (D : Digraph (Fin n)) (label : Fin n → Fin k),
        0 < n → IsOriented D → ProperLabeling D label → Function.Surjective label →
        ∀ b : ℝ, d₀ ≤ b → meanUnderlyingDegree D ≤ b →
          c * (n : ℝ) * (iterLogFactor b : ℝ) / b ≤ meanForwardSet D label ∧
            ∃ S : Finset (Fin n), InducedAcyclic D S ∧
              c * (n : ℝ) * (iterLogFactor b : ℝ) / b ≤ (S.card : ℝ) :=
  forwardSetMean_of_sampler hasDisjointClassSampler

end QuasiKernelBounds
