import Definitions.Def_QuasiKernelBoundsForward
import QuasiKernelBounds.SamplerLaw

set_option autoImplicit false

namespace QuasiKernelBounds

open BorelGraphMission

/-- A draw before the independent order of the label blocks is sampled. The
unused block identifiers have no effect on the order of the original labels. -/
structure SamplerData {n k c : ℕ} (D : Digraph (Fin n)) (classOf : Fin n → Fin c)
    (label : Fin n → Fin k) (q eta xi : ℝ) where
  Outcome : Type
  finiteOutcome : Fintype Outcome
  law : @FiniteLaw Outcome finiteOutcome
  block : Outcome → Fin k → Fin k
  fine : Outcome → Equiv.Perm (Fin k)
  selected : Outcome → Finset (Fin n)
  merged : Outcome → Equiv.Perm (Fin k) → Equiv.Perm (Fin k)
  merged_lt_iff : ∀ ω coarse a b,
    merged ω coarse a < merged ω coarse b ↔
      coarse (block ω a) < coarse (block ω b) ∨
        (block ω a = block ω b ∧ fine ω a < fine ω b)
  within : ∀ ω, 0 < law.mass ω → ∀ x ∈ selected ω, ∀ y ∈ selected ω,
    classOf x = classOf y → D.Arc x y →
      block ω (label x) = block ω (label y) ∧ fine ω (label x) < fine ω (label y)
  marginal : ∀ x, law.prob (fun ω => x ∈ selected ω) = q
  pair : ∀ x y, classOf x ≠ classOf y → label x ≠ label y →
    law.prob (fun ω => x ∈ selected ω ∧ y ∈ selected ω) ≤ (1 + eta) * q^2
  pair_same_block : ∀ x y, classOf x ≠ classOf y → label x ≠ label y →
    law.prob (fun ω => x ∈ selected ω ∧ y ∈ selected ω ∧ block ω (label x) = block ω (label y))
      ≤ xi * q^2
  uniform_merged : ∀ f : Equiv.Perm (Fin k) → ℝ,
    law.mean (fun ω => FiniteLaw.uniform.mean (fun coarse => f (merged ω coarse))) =
      FiniteLaw.uniform.mean f

/-- The finite-law version of the disjoint-class sampler used in the
forward-set estimate. -/
def HasDisjointClassSampler : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (n k c Dmax : ℕ) (D : Digraph (Fin n)) (classOf : Fin n → Fin c)
      (label : Fin n → Fin k) (T eta xi : ℝ),
      IsOriented D →
      (∀ i, Fintype.card {v // classOf v = i} ≤ Dmax) →
      (∀ x y, classOf x = classOf y → D.Arc x y → label x ≠ label y) →
      1 ≤ T → 0 < eta → eta ≤ 1 → 0 < xi → xi ≤ 1 →
      Real.exp (C * (1 + T + eta⁻¹ + xi⁻¹)^2) ≤ (Dmax : ℝ) →
      Nonempty (SamplerData D classOf label (T / Dmax) eta xi)

end QuasiKernelBounds
