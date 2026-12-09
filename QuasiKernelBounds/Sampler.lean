import QuasiKernelBounds.SamplerRawBounds
import QuasiKernelBounds.SamplerCalibration
import QuasiKernelBounds.SamplerInterface

set_option autoImplicit false

namespace QuasiKernelBounds

open BorelGraphMission FiniteLaw SamplerUniform

/-- Assemble the calibrated vertex sample with the uniform merged label order. -/
private noncomputable def samplerOfParameters {n k c Dmax : ℕ} {T eta xi : ℝ}
    (D : Digraph (Fin n)) (classOf : Fin n → Fin c) (label : Fin n → Fin k)
    (hD : IsOriented D) (hclass : ∀ i, Fintype.card {v // classOf v = i} ≤ Dmax)
    (hproper : ∀ x y, classOf x = classOf y → D.Arc x y → label x ≠ label y)
    (hT : 1 ≤ T) (heta : 0 < eta) (hxi : 0 < xi) (P : SamplerParameters T eta xi Dmax) :
    SamplerData D classOf label (T / Dmax) eta xi := by
  classical
  let H := mkHeavyProcess classOf label hclass P
  have heps : H.eps = P.eps := rfl
  let R := SamplerRaw.rawSample H P heps D hD (zero_le_one.trans hT) heta.le hxi.le
  let rawBlock (τ : ClassLabelTags c k) (u : R.Outcome) := SamplerRaw.blockId H P τ u
  let rawFine (u : R.Outcome) : FineDraw k P.bins := u.2.2.1
  refine
    { Outcome := R.CalibratedOutcome
      finiteOutcome := inferInstance
      law := R.calibratedLaw
      block := fun ω => compress (rawBlock ω.1 ω.2.1)
      fine := fun ω => fineOrder (rawBlock ω.1 ω.2.1) (rawFine ω.2.1)
      selected := R.calibratedPick
      merged := fun ω => merged (rawBlock ω.1 ω.2.1) (rawFine ω.2.1)
      merged_lt_iff := fun ω => merged_lt_iff_fineOrder (rawBlock ω.1 ω.2.1) (rawFine ω.2.1)
      within := ?_
      marginal := R.calibratedMarginal
      pair := fun _ _ => R.calibratedPair
      pair_same_block := ?_
      uniform_merged := ?_ }
  · intro ω hω x hx y hy hc harc
    exact SamplerRaw.rawWithin H P heps D hD hproper ω.1 ω.2.1 (R.calibratedRawPos ω hω)
      (R.calibratedSubset ω hx) (R.calibratedSubset ω hy) hc harc
  · intro x y hc hl
    exact R.calibratedSamePair hc hl
  · intro f
    let stat (τ : ClassLabelTags c k) (u : R.Outcome) :=
      (uniform : FiniteLaw (Equiv.Perm (Fin k))).mean
        (fun coarse => f (merged (rawBlock τ u) (rawFine u) coarse))
    change R.calibratedLaw.mean (fun ω => stat ω.1 ω.2.1) = _
    rw [R.calibratedLaw_mean_projection stat]
    have hOrder (τ : ClassLabelTags c k) :
        (R.law τ).mean (stat τ) =
          (classLabelBinLaw c k P.bins P.bins_pos).mean
            (fun bin => (LowProcess.fineLaw k P.bins).mean (fun fine =>
              (uniform : FiniteLaw (Equiv.Perm (Fin k))).mean (fun coarse =>
                f (merged (blockId τ.2 bin.2) fine coarse)))) :=
      SamplerRaw.mean_law_order H P heps D hD τ (fun bin fine =>
        (uniform : FiniteLaw (Equiv.Perm (Fin k))).mean (fun coarse =>
          f (merged (blockId τ.2 bin) fine coarse)))
    simp only [hOrder, classLabelTagLaw, classLabelBinLaw, mean_tensor, mean_const]
    exact mean_merged_uniform P.bins_pos f

/-- The disjoint-class sampler exists at the required exponential scale. -/
theorem hasDisjointClassSampler : HasDisjointClassSampler := by
  refine ⟨samplerExponent, by norm_num [samplerExponent], ?_⟩
  intro n k c Dmax D classOf label T eta xi hD hclass hproper hT heta heta₁ hxi hxi₁ hlarge
  obtain ⟨P⟩ := sampler_parameters hT heta heta₁ hxi hxi₁ hlarge
  exact ⟨samplerOfParameters D classOf label hD hclass hproper hT heta hxi P⟩

end QuasiKernelBounds
