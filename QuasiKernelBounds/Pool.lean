import QuasiKernelBounds.PoolForward
import QuasiKernelBounds.PoolInduction
import QuasiKernelBounds.PoolParameters
import QuasiKernelBounds.PoolTails

set_option autoImplicit false

namespace QuasiKernelBounds

open BorelGraphMission BernoulliSample

universe u

/-- The eligible-pool bound, obtained from the forward-set estimate. -/
theorem eligiblePoolGeneral_of_forward {c d₀ : ℝ} (hc : 0 < c) (hf : PoolForwardBound c d₀) :
    ∃ b₀ : ℕ, ∃ κ : ℝ, 0 < κ ∧
      ∀ (V : Type u) [Fintype V] [DecidableEq V] (D : Digraph V), IsOriented D →
        ∀ (X : Finset V), (∀ x, Eligible D x → x ∈ X) →
          ∀ (b : ℕ), b₀ ≤ b →
            (∀ x ∈ X, (outNeighborsWithin D X x).card ≤ b) →
            ∃ Q : Finset V, OutwardQuasiKernel D Q ∧
              (X.card : ℝ) * Real.sqrt (κ * (iterLogFactor (b : ℝ) : ℝ) / (b : ℝ)) ≤
                (((closedOut D Q) ∩ X).card : ℝ) := by
  classical
  obtain ⟨κ,hκ,b₀,hParams⟩ := pool_sampling_parameters c d₀ hc
  refine ⟨b₀,κ,hκ,?_⟩
  intro V _ _ D hD X hX b hB hNeigh
  let a : ℝ := Real.sqrt (κ * (iterLogFactor (b : ℝ) : ℝ) / (b : ℝ))
  obtain ⟨p,t,hb,ha,ha₁,hp,hp₁,ht,hpt,hTail,hDeg,hEstimate⟩ := hParams b hB
  have h : ∃ Q, OutwardQuasiKernel D Q ∧
      a * (X.card : ℝ) ≤ (poolCoverage D X Q : ℝ) := by
    apply poolBound_of_small_kernels ha b ?_ V D hD X hX hNeigh
    intro W _ _ E hE Z hZ hBound hSize hCoverSmall hKernelsSmall
    have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
    let F := Z.powerset.filter (OutwardQuasiKernel E)
    let coverage (Q : Finset W) := (closedOut E Q) ∩ Z
    let Bad (seed : W → Bool) : Prop := ∃ Q ∈ F,
      32 * (a ^ 2 * (Z.card : ℝ)) ≤ ((sample (coverage Q) seed).card : ℝ)
    have hF : F ⊆ Z.powerset := Finset.filter_subset _ _
    have hFQ (Q : Finset W) (hQ : OutwardQuasiKernel E Q) : Q ∈ F :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (fun v hv => hZ _ ⟨Q,hQ,hv⟩),hQ⟩
    have hBad : prob p Bad ≤ p / 4 :=
      prob_many_hits_le ha ha₁ hp hp₁ ht hpt hTail Z F hF coverage
        (fun Q hQ => (hCoverSmall Q (Finset.mem_filter.mp hQ).2).le)
        (fun Q hQ => (hKernelsSmall Q (Finset.mem_filter.mp hQ).2).le) hSize.le
    have hZpos : Z.Nonempty := by
      by_contra h
      have he := Finset.not_nonempty_iff_eq_empty.mp h
      norm_num [he] at hSize
    obtain ⟨seed,hClear,hSamples,hArcs⟩ := choose_sparse_sample hp hp₁ hb' E Z hZpos
      (by exact_mod_cast poolArcs_card_le E Z b hBound) Bad hBad
    let Y := sample Z seed
    have hZreal : 0 < (Z.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hZpos
    have hYreal : 0 < (Y.card : ℝ) := (by positivity : 0 < p * Z.card / 2).trans_le hSamples
    have hYpos : Y.Nonempty := Finset.card_pos.mp (by exact_mod_cast hYreal)
    have hMean : 2 * ((poolArcs E Y).card : ℝ) / Y.card ≤ 8 * p * (b : ℝ) := by
      apply (div_le_iff₀ hYreal).mpr
      calc
        _ ≤ 2 * (4 * p * b * Y.card) := mul_le_mul_of_nonneg_left hArcs (by norm_num)
        _ = _ := by ring
    obtain ⟨S,hSY,hSA,hSSize⟩ := acyclic_subset_of_poolForward hf E hE Y hYpos hDeg hMean
    obtain ⟨Q,hQ,hQS⟩ := acyclic_covered E S hSA
    apply hClear
    refine ⟨Q,hFQ Q hQ,?_⟩
    have hSub : S ⊆ sample (coverage Q) seed := by
      intro x hx
      obtain ⟨hz,hs⟩ := (mem_sample Z seed x).mp (hSY hx)
      exact (mem_sample _ _ _).mpr ⟨Finset.mem_inter.mpr ⟨hQS hx,hz⟩,hs⟩
    have hCardSub : (S.card : ℝ) ≤ (sample (coverage Q) seed).card := by
      exact_mod_cast Finset.card_le_card hSub
    exact ((hEstimate (Z.card : ℝ) (Y.card : ℝ) (by positivity) hSamples).trans
      hSSize).trans hCardSub
  simpa only [a,poolCoverage,mul_comm] using h

/-- Lemma 2.1 reduced to the forward-set estimate. -/
theorem eligiblePool_of_forward {c d₀ : ℝ} (hc : 0 < c) (hf : PoolForwardBound c d₀) :
    ∃ b₀ : ℕ, ∃ κ : ℝ, 0 < κ ∧
      ∀ (n : ℕ) (D : Digraph (Fin n)), IsOriented D →
        ∀ (X : Finset (Fin n)), (∀ x, Eligible D x → x ∈ X) →
          ∀ (b : ℕ), b₀ ≤ b →
            (∀ x ∈ X, (outNeighborsWithin D X x).card ≤ b) →
            ∃ Q : Finset (Fin n), OutwardQuasiKernel D Q ∧
              (X.card : ℝ) * Real.sqrt (κ * (iterLogFactor (b : ℝ) : ℝ) / (b : ℝ)) ≤
                (((closedOut D Q) ∩ X).card : ℝ) := by
  obtain ⟨b₀,κ,hκ,h⟩ := eligiblePoolGeneral_of_forward.{0} hc hf
  exact ⟨b₀,κ,hκ,fun n => h (Fin n)⟩

end QuasiKernelBounds
