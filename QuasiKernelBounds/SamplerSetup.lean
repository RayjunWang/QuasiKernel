import QuasiKernelBounds.SamplerParameters
import QuasiKernelBounds.SamplerHeavy
import QuasiKernelBounds.SamplerCandidates

set_option autoImplicit false

namespace QuasiKernelBounds

/-- Specialize the heavy-vertex process to the input classes and numerical parameters. -/
noncomputable def mkHeavyProcess {n c k Dmax : ℕ} {T eta xi : ℝ}
    (classOf : Fin n → Fin c) (label : Fin n → Fin k)
    (hclass : ∀ i, Fintype.card {v // classOf v = i} ≤ Dmax)
    (P : SamplerParameters T eta xi Dmax) : HeavyProcess n c k where
  classOf := classOf
  label := label
  eps := P.eps
  D := Dmax
  eps_nonneg := P.eps_pos.le
  D_pos := by
    by_contra! h
    have hz : Dmax = 0 := by omega
    have hbins : (0 : ℝ) < P.bins := by exact_mod_cast P.bins_pos
    have h := P.candidate_rate
    simp only [hz, Nat.cast_zero, div_zero] at h
    exact (div_pos P.proposal_pos hbins).ne' h
  class_bound i := by
    let S := Finset.univ.filter fun x => classOf x = i
    let f : S → {v // classOf v = i} := fun x => ⟨x.val, (Finset.mem_filter.mp x.property).2⟩
    have hf : Function.Injective f := fun x y h => Subtype.ext
      (congrArg (fun v : {v // classOf v = i} => v.val) h)
    exact ((Fintype.card_coe S).symm.trans_le (Fintype.card_le_of_injective f hf)).trans (hclass i)

private lemma low_bucket_bound {n c k : ℕ} {T eta xi : ℝ}
    (H : HeavyProcess n c k) (P : SamplerParameters T eta xi H.D)
    (τ : ClassLabelTags c k) (hHEps : H.eps = P.eps) (u : Fin c × Fin k) :
    (Nat.card {v : Fin n // (H.classOf v, H.label v) = u ∧
      (¬H.high v ∧ tagMatch H.classOf H.label H.high τ v)} : ℝ) * P.proposal ≤ 1 := by
  classical
  let Y := {v : Fin n // (H.classOf v, H.label v) = u ∧
    (¬H.high v ∧ tagMatch H.classOf H.label H.high τ v)}
  change (Nat.card Y : ℝ)*P.proposal ≤ 1
  rcases isEmpty_or_nonempty Y with hE | hY
  · letI := hE
    simp [Nat.card_eq_fintype_card]
  · obtain ⟨x⟩ := hY
    let S := H.fiber (H.classOf x.val) (H.label x.val)
    let f : Y → S := fun y => ⟨y.val, by
      have he : (H.classOf y.val, H.label y.val) = (H.classOf x.val, H.label x.val) :=
        y.property.1.trans x.property.1.symm
      simp only [S, HeavyProcess.fiber, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩⟩
    have hf : Function.Injective f := fun _ _ h => Subtype.ext
      (congrArg (fun v : S => (v : Fin n)) h)
    have hcard : Nat.card Y ≤ S.card := by
      rw [Nat.card_eq_fintype_card, ← Fintype.card_coe S]
      exact Fintype.card_le_of_injective f hf
    have hcard' : (Nat.card Y : ℝ) ≤ S.card := by exact_mod_cast hcard
    have hS : ((S.card : ℕ) : ℝ) < H.eps * (H.D : ℝ) :=
      lt_of_not_ge x.property.2.1
    have hmul := mul_le_mul_of_nonneg_right (hcard'.trans hS.le) P.proposal_pos.le
    rw [hHEps] at hmul
    have hb := P.beta_le
    linarith only [hmul,hb,P.collision_eq]

/-- The proposal distribution restricted to the light vertices with matching tags. -/
noncomputable def lowCandidates {n c k : ℕ} {T eta xi : ℝ}
    (H : HeavyProcess n c k) (P : SamplerParameters T eta xi H.D)
    (τ : ClassLabelTags c k) (hHEps : H.eps = P.eps) : CandidateProcess n c k P.bins where
  classOf := H.classOf
  label := H.label
  allowed x := ¬H.high x ∧ tagMatch H.classOf H.label H.high τ x
  p := P.proposal
  p_nonneg := P.proposal_pos.le
  bins_pos := P.bins_pos
  bucket_bound := low_bucket_bound H P τ hHEps

lemma lowCandidate_rate {n c k : ℕ} {T eta xi : ℝ} (H : HeavyProcess n c k)
    (P : SamplerParameters T eta xi H.D) (τ : ClassLabelTags c k) (hHEps : H.eps = P.eps) :
    (lowCandidates H P τ hHEps).rate = (P.K : ℝ)/(H.D : ℝ) :=
  P.candidate_rate

lemma lowCandidate_cap_pos {n c k : ℕ} {T eta xi : ℝ} (H : HeavyProcess n c k)
    (P : SamplerParameters T eta xi H.D) : 0 < P.cap := by
  by_contra! h
  have hz : P.cap = 0 := by omega
  have hh := P.cap_bound
  have hk : 0 ≤ (P.K : ℝ) := Nat.cast_nonneg _
  simp only [hz, Nat.cast_zero, mul_zero, zero_div] at hh
  linarith only [hh,hk]

lemma lowCandidate_markov_size {n c k : ℕ} {T eta xi : ℝ} (H : HeavyProcess n c k)
    (P : SamplerParameters T eta xi H.D) (τ : ClassLabelTags c k) (hHEps : H.eps = P.eps) :
    1+(H.D : ℝ)*(lowCandidates H P τ hHEps).rate ≤ P.beta*(P.cap : ℝ) := by
  rw [lowCandidate_rate H P τ hHEps]
  have hD : (H.D : ℝ) ≠ 0 := by exact_mod_cast H.D_pos.ne'
  rw [mul_comm (H.D : ℝ), div_mul_cancel₀ _ hD]
  have hb := P.cap_bound
  have hk : 0 ≤ (P.K : ℝ) := Nat.cast_nonneg _
  linarith only [hb,hk]

end QuasiKernelBounds



