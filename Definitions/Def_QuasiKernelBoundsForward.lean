import Definitions.Def_QuasiKernelBoundsCore
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Perm

set_option autoImplicit false

namespace QuasiKernelBounds

open BorelGraphMission
open scoped BigOperators

universe u v

/-- A proper labeling distinguishes the endpoints of each arc. -/
def ProperLabeling {V : Type u} {L : Type v} (D : Digraph V) (label : V → L) : Prop :=
  ∀ ⦃x y : V⦄, D.Arc x y → label x ≠ label y

/-- The permutation assigns each label its position in the order. -/
def IsForward {V : Type u} {k : ℕ} (D : Digraph V) (label : V → Fin k)
    (order : Equiv.Perm (Fin k)) (S : Finset V) : Prop :=
  ∀ ⦃x y : V⦄, x ∈ S → y ∈ S → D.Arc x y → order (label x) < order (label y)

/-- Maximum size of a forward set for a fixed order of the labels. -/
noncomputable def forwardMaximum {V : Type u} [Fintype V] {k : ℕ} (D : Digraph V)
    (label : V → Fin k) (order : Equiv.Perm (Fin k)) : ℕ := by
  classical
  exact ((Finset.univ : Finset V).powerset.filter (IsForward D label order)).sup Finset.card

/-- Uniform average of the forward-set maximum over all label orders. -/
noncomputable def meanForwardSet {V : Type u} [Fintype V] {k : ℕ} (D : Digraph V)
    (label : V → Fin k) : ℝ :=
  (∑ order : Equiv.Perm (Fin k), (forwardMaximum D label order : ℝ)) /
    (Fintype.card (Equiv.Perm (Fin k)) : ℝ)

/-- The mean underlying degree counts each unordered adjacent pair twice. -/
noncomputable def meanUnderlyingDegree {V : Type u} [Fintype V] (D : Digraph V) : ℝ := by
  classical
  let incidences := (Finset.univ : Finset (V × V)).filter fun xy => D.Adj xy.1 xy.2
  exact (incidences.card : ℝ) / (Fintype.card V : ℝ)

end QuasiKernelBounds
