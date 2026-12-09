import QuasiKernelBounds.SamplerLaw
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Sion

set_option autoImplicit false

namespace QuasiKernelBounds.FiniteLaw

open scoped BigOperators

private noncomputable def linearScore {I : Type*} [Fintype I] (a : I → ℝ) :
    (I → ℝ) →ₗ[ℝ] ℝ :=
  ∑ i, a i • LinearMap.proj i

private theorem linearScore_apply {I : Type*} [Fintype I] (a x : I → ℝ) :
    linearScore a x = ∑ i, a i * x i := by
  simp [linearScore, LinearMap.sum_apply]

/-- The finite minimax step. If every input law admits a pure response with
the stated payoff, one mixed response works against every pure input. -/
theorem exists_mixed_response {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (payoff : I → J → ℝ) (a : ℝ)
    (h : ∀ p : FiniteLaw I, ∃ j, a ≤ p.mean (fun i => payoff i j)) :
    ∃ q : FiniteLaw J, ∀ i, a ≤ q.mean (payoff i) := by
  classical
  let X := stdSimplex ℝ I
  let Y := stdSimplex ℝ J
  let score (p : I → ℝ) (q : J → ℝ) := ∑ i, p i * (∑ j, q j * payoff i j)
  have hleft (q : J → ℝ) :
      (fun p => score p q) = linearScore (fun i => ∑ j, q j * payoff i j) := by
    funext p
    simp [score, linearScore_apply, mul_comm]
  have hright (p : I → ℝ) :
      score p = linearScore (fun j => ∑ i, p i * payoff i j) := by
    funext q
    simp only [score, linearScore_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  have hLc (q : J → ℝ) : Continuous (fun p => score p q) := by
    unfold score
    exact continuous_finset_sum _ fun i _ => (continuous_apply i).mul continuous_const
  have hRc (p : I → ℝ) : Continuous (score p) := by
    unfold score
    exact continuous_finsetSum _ fun i _ => continuous_const.mul
      (continuous_finsetSum _ fun j _ => (continuous_apply j).mul continuous_const)
  have hX : X.Nonempty := ⟨Pi.single (Classical.choice (inferInstance : Nonempty I)) 1,
    single_mem_stdSimplex _ _⟩
  have hY : Y.Nonempty := ⟨Pi.single (Classical.choice (inferInstance : Nonempty J)) 1,
    single_mem_stdSimplex _ _⟩
  obtain ⟨p, hp, q, hq, hopt⟩ := Sion.exists_isSaddlePointOn (f := score)
    hX (convex_stdSimplex ℝ I) (isCompact_stdSimplex ℝ I)
    (fun q _ => (hLc q).lowerSemicontinuous.lowerSemicontinuousOn _)
    (fun q _ => by rw [hleft q]; exact ((linearScore _).convexOn (convex_stdSimplex ℝ I)).quasiconvexOn)
    (convex_stdSimplex ℝ J) hY (isCompact_stdSimplex ℝ J)
    (fun p _ => (hRc p).upperSemicontinuous.upperSemicontinuousOn _)
    (fun p _ => by rw [hright p]; exact ((linearScore _).concaveOn (convex_stdSimplex ℝ J)).quasiconcaveOn)
  obtain ⟨j, hj⟩ := h ⟨p, hp.1, hp.2⟩
  refine ⟨⟨q, hq.1, hq.2⟩, fun i => ?_⟩
  have hopt' := hopt (Pi.single i 1) (single_mem_stdSimplex _ _)
    (Pi.single j 1) (single_mem_stdSimplex _ _)
  have hleft' : score p (Pi.single j 1) = (⟨p, hp.1, hp.2⟩ : FiniteLaw I).mean (fun i => payoff i j) := by
    simp [score, mean, Pi.single_apply, ite_mul, eq_comm]
  have hright' : score (Pi.single i 1) q = (⟨q, hq.1, hq.2⟩ : FiniteLaw J).mean (payoff i) := by
    simp [score, mean, Pi.single_apply, ite_mul, eq_comm]
  rw [hleft', hright'] at hopt'
  exact hj.trans hopt'

end QuasiKernelBounds.FiniteLaw
