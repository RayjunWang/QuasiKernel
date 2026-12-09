import QuasiKernelBounds.MainFromFamily

set_option autoImplicit false

namespace QuasiKernelBounds

open BorelGraphMission

/-- The coverage estimate on eligible vertices yields a covering family by successive deletion. -/
theorem coveringFamily_of_eligibleGrowth
    (hGrow : ∃ c : ℝ, 0 < c ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V], Nonempty V →
        ∀ D : Digraph V, IsOriented D →
          ∃ Q : Finset V, OutwardQuasiKernel D Q ∧
            c * ((eligibleVertices D).card : ℝ) ^ (2/3 : ℝ) *
                cubeRoot (iterLogFactor ((eligibleVertices D).card : ℝ) : ℝ) ≤
              (((closedOut D Q) ∩ eligibleVertices D).card : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ CoveringFamilyBound C := by
  obtain ⟨c,hc,hGrow⟩ := hGrow
  refine ⟨18/c,by positivity,fun N n hN hn D => ?_⟩
  let E := orient D
  have hChoose (V : Type) [Fintype V] [DecidableEq V] (_ : Fintype.card V ≤ N)
      (hne : Nonempty V) (G : Digraph V) (hG : IsOriented G) :
      ∃ Q : Finset V, OutwardQuasiKernel G Q ∧
        coverPotential c N ((eligibleVertices G).card - ((closedOut G Q) ∩ eligibleVertices G).card) + 1 ≤
          coverPotential c N (eligibleVertices G).card := by
    letI := hne
    obtain ⟨Q,hQ,hBound⟩ := hGrow V hne G hG
    have hPos : 0 < (eligibleVertices G).card := Finset.card_pos.mpr
      ((quasiKernel_nonempty G Q hQ).mono (subset_eligibleVertices G Q hQ))
    exact ⟨Q,hQ,coverPotential_drop hc N hPos (Finset.card_le_card Finset.inter_subset_right) hBound⟩
  obtain ⟨k,Q,hk,hQ,hCover⟩ := coveringFamily_of_potential N (coverPotential c N)
    (coverPotential_nonneg hc N) (coverPotential_mono hc N) hChoose E (orient_oriented D)
    (by simpa only [Fintype.card_fin] using hn)
  have hCard : (eligibleVertices E).card ≤ N := by
    exact (Finset.card_le_univ _).trans (by simpa only [Fintype.card_fin] using hn)
  refine ⟨k,Q,hk.trans (coverPotential_bound hc hN hCard),fun i => quasiKernel_of_orient D (Q i) (hQ i),?_⟩
  intro x
  obtain ⟨i,hi⟩ := hCover x
  exact ⟨i,closeOut_orient_subset D (Q i) hi⟩

end QuasiKernelBounds
