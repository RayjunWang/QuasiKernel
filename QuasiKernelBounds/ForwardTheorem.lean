import QuasiKernelBounds.ForwardMinimal
import QuasiKernelBounds.ForwardSample
import QuasiKernelBounds.IterLog

open scoped BigOperators Finset

namespace QuasiKernelBounds.Forward

open BorelGraphMission

private noncomputable def sampleSize (g a : ℝ) : ℝ := 100000*g*(a+1)

private noncomputable def pairSlack (g a : ℝ) : ℝ := sampleSlack g/(2*sampleSize g a)

private noncomputable def samplerThreshold (C g a : ℝ) : ℝ :=
  Real.exp (C*(1+sampleSize g a+(sampleSlack g)⁻¹+(pairSlack g a)⁻¹)^2)

private def CanSample (C : ℝ) : Prop :=
  ∀ (n k c Dmax : ℕ) (D : Digraph (Fin n)) (classOf : Fin n → Fin c)
      (lab : Fin n → Fin k) (T eta xi : ℝ),
    IsOriented D →
    (∀ i, Fintype.card {v // classOf v = i} ≤ Dmax) →
    (∀ x y, classOf x = classOf y → D.Arc x y → lab x ≠ lab y) →
    1 ≤ T → 0 < eta → eta ≤ 1 → 0 < xi → xi ≤ 1 →
    Real.exp (C*(1+T+eta⁻¹+xi⁻¹)^2) ≤ (Dmax : ℝ) →
    Nonempty (SamplerData D classOf lab (T/Dmax) eta xi)

private lemma sampleSize_large {g a : ℝ} (hg : 1 ≤ g) (ha : 1 ≤ a) :
    1 ≤ sampleSize g a := by
  have h := mul_le_mul hg (show 1 ≤ a+1 by linarith) (by norm_num) (by linarith)
  dsimp [sampleSize]
  nlinarith only [h]

private lemma sampleSlack_pos {g : ℝ} (hg : 0 < g) : 0 < sampleSlack g := by
  dsimp [sampleSlack]
  positivity

private lemma sampleSlack_le_one {g : ℝ} (hg : 1 ≤ g) : sampleSlack g ≤ 1 := by
  unfold sampleSlack
  apply (div_le_iff₀ (by linarith : (0 : ℝ) < 1000*g)).2
  linarith

private lemma pairSlack_pos {g a : ℝ} (hg : 1 ≤ g) (ha : 1 ≤ a) :
    0 < pairSlack g a := by
  have hB : 0 < sampleSize g a := by linarith [sampleSize_large hg ha]
  exact div_pos (sampleSlack_pos (by linarith)) (by positivity)

private lemma pairSlack_le_one {g a : ℝ} (hg : 1 ≤ g) (ha : 1 ≤ a) :
    pairSlack g a ≤ 1 := by
  have hB := sampleSize_large hg ha
  unfold pairSlack
  apply (div_le_iff₀ (by linarith : 0 < 2*sampleSize g a)).2
  linarith only [sampleSlack_le_one hg,hB]

private lemma bound_step {C g a a' : ℝ} (hSampler : CanSample C)
    (hg : 1 ≤ g) (ha : 1 ≤ a) (ha'₁ : 4*a ≤ a') (ha'₂ : 100*(g+1) ≤ a')
    (ha'₃ : samplerThreshold C g a ≤ a') (hOld : HasForwardBound g a) :
    HasForwardBound (g+stepGain) a' := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro k D lab hD hlab
    by_contra! hB
    obtain ⟨d,hn,hm,hd,has,_,hΔ,hΔ',hcommon⟩ :=
      minimum_violation_structure hg ha ha'₁ ha'₂ hOld ih D lab hD hlab hB
    have hd0 : 0 < d := by linarith
    have hg0 : 0 < g := by linarith
    have ha'0 : 0 < a' := by linarith
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
    obtain ⟨π,hcross⟩ := exists_center_partition D hg0 hd0 hΔ'
      (by simpa only [Fintype.card_fin] using hm)
      (by simpa only [Fintype.card_fin] using hcommon.le)
    let F := center D π
    let R := crossGraph D F
    let U := d+a'/2+1
    let Dmax := ⌈U⌉₊
    let B := sampleSize g a
    let s := sampleSlack g
    let xi := pairSlack g a
    have hU : 0 ≤ U := by dsimp [U]; positivity
    have hceil : U ≤ (Dmax : ℝ) := Nat.le_ceil _
    have hceil' : (Dmax : ℝ) < U+1 := Nat.ceil_lt_add_one hU
    have hupper : (Dmax : ℝ) ≤ 2*d := by dsimp [U] at hceil'; linarith
    have hlower : d ≤ (Dmax : ℝ) := by dsimp [U] at hceil; linarith
    have hDmax : 0 < (Dmax : ℝ) := hd0.trans_le hlower
    have hsize (v : Fin n) : Fintype.card {x // F x = v} ≤ Dmax := by
      apply (card_center_class_le D π v).trans
      have hcv := card_closedNeighbors D v
      have hbound : ((closedNeighbors D v).card : ℝ) ≤ Dmax := by
        dsimp [U] at hceil
        linarith only [hcv,hΔ v,hceil]
      exact_mod_cast hbound
    have hth : Real.exp (C*(1+B+s⁻¹+xi⁻¹)^2) ≤ (Dmax : ℝ) :=
      ha'₃.trans (has.le.trans hlower)
    let q := B/(Dmax : ℝ)
    have hB1 : 1 ≤ B := sampleSize_large hg ha
    have hBp : 0 < B := by linarith
    have hq : 0 < q := div_pos hBp hDmax
    have hqlo : B/2 ≤ q*d := by
      dsimp [q]
      rw [div_mul_eq_mul_div]
      apply (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hDmax).2
      nlinarith only [mul_le_mul_of_nonneg_left hupper hBp.le]
    have hqhi : q*d ≤ B := by
      dsimp [q]
      rw [div_mul_eq_mul_div, div_le_iff₀ hDmax]
      exact mul_le_mul_of_nonneg_left hlower hBp.le
    have hs0 : 0 < s := sampleSlack_pos hg0
    have hxi0 : 0 < xi := pairSlack_pos hg ha
    obtain ⟨S⟩ := hSampler n k n Dmax D F lab B s xi hD hsize
      (fun _ _ _ harc => hlab harc) hB1 hs0 (sampleSlack_le_one hg) hxi0
      (pairSlack_le_one hg ha) hth
    obtain ⟨j,r,hJlo,hJhi,hr0,hR,hmean⟩ := sampler_forward_mean_bound S hOld hg0.le
      (by linarith) hD hlab hxi0.le
    have hJlo' : (1-s)*(q*n) ≤ j := by
      have hxi : xi*B = s/2 := by
        change s/(2*B)*B = s/2
        field_simp
      have hmul := mul_le_mul_of_nonneg_left hqhi hxi0.le
      rw [hxi] at hmul
      have hprod := mul_le_mul_of_nonneg_right hmul (show 0 ≤ q*(n : ℝ) by positivity)
      have hident : 2*(xi*q^2*arcCount D) = (xi*(q*d))*(q*(n : ℝ)) := by
        calc
          _ = (xi*q^2)*(2*arcCount D) := by ring
          _ = _ := by rw [← hm]; ring
      rw [hident] at hJlo
      nlinarith only [hprod,hJlo,hs0,show 0 ≤ s*(q*(n : ℝ)) by positivity]
    have hr : 2*r ≤ (q*n)*(q*d)*(1+s)*(1-1/(8*g)) := by
      have hM := mul_le_mul_of_nonneg_left hcross
        (show 0 ≤ (1+s)*q^2 by positivity)
      have hR' := mul_le_mul_of_nonneg_left (hR.trans hM) (by norm_num : (0 : ℝ) ≤ 2)
      have heq : 2*((1+s)*q^2*(arcCount D*(1-1/(8*g)))) =
          (q*n)*(q*d)*(1+s)*(1-1/(8*g)) := by
        calc
          _ = (2*arcCount D)*((1+s)*q^2*(1-1/(8*g))) := by ring
          _ = _ := by rw [← hm]; ring
      rwa [heq] at hR'
    have hnew := (sampled_ratio_lower hn0 hd0 hg ha hq (le_refl B) hqlo
      hJlo' hJhi hr0 hr).trans hmean
    rw [quotient_by_degree _ _ _ _ _ hn0 hm] at hB
    have hle : (g+stepGain)*(n : ℝ)/(d+a') ≤ (g+1/10)*(n : ℝ)/d := by
      calc
        _ ≤ (g+1/10)*(n : ℝ)/(d+a') := by
          apply div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right _ hn0.le) (by positivity)
          norm_num [stepGain]
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hd0 (by linarith)
    exact (not_lt_of_ge (hle.trans hnew) hB)


private lemma bound_mono_shift {a b g : ℝ} (ha : 0 < a) (hab : a ≤ b) (hg : 0 ≤ g)
    (h : HasForwardBound g a) : HasForwardBound g b := by
  intro n k D lab hD hlab
  by_cases hn : n = 0
  · simpa only [hn, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div] using
      h n k D lab hD hlab
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hm : 0 ≤ arcCount D := arcCount_nonneg D
    have hdenom : 0 < 2*arcCount D+a*n := by positivity
    have hstep : 2*arcCount D+a*n ≤ 2*arcCount D+b*n :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hab hn0.le)
    exact (div_le_div_of_nonneg_left (by positivity) hdenom hstep).trans (h n k D lab hD hlab)

private lemma tower_cast_mono : Monotone (fun i => (powTower i : ℝ)) :=
  fun i j h => by
    change (powTower i : ℝ) ≤ (powTower j : ℝ)
    exact_mod_cast powTower_strictMono.monotone h

private lemma tower_cast_ge (i : ℕ) : (i : ℝ)+1 ≤ (powTower i : ℝ) := by
  exact_mod_cast powTower_ge_index i

private lemma tower_cast_square (i : ℕ) : (powTower i : ℝ)^2 ≤ (powTower (i+1) : ℝ) := by
  exact_mod_cast powTower_sq_le_next i

private lemma tower_step_power (i : ℕ) : (powTower i : ℝ)^8 ≤ (powTower (i+3) : ℝ) := by
  calc
    _ = (((powTower i : ℝ)^2)^2)^2 := by ring
    _ ≤ (((powTower (i+1) : ℝ))^2)^2 := by gcongr; exact tower_cast_square i
    _ ≤ ((powTower (i+2) : ℝ))^2 := by
      gcongr
      exact tower_cast_square (i+1)
    _ ≤ _ := tower_cast_square (i+2)

private lemma threshold_poly {C g a : ℝ} (hC : 0 < C) (hg : 1 ≤ g) (hga : g ≤ a) :
    samplerThreshold C g a ≤ Real.exp (C*10^18*a^6) := by
  have ha : 1 ≤ a := hg.trans hga
  have hg0 : 0 < g := by linarith
  have ha0 : 0 < a := by linarith
  have hs : (sampleSlack g)⁻¹ = 1000*g := by
    rw [sampleSlack, one_div, inv_inv]
  have hxi : (pairSlack g a)⁻¹ = 2*sampleSize g a*(1000*g) := by
    rw [pairSlack, inv_div, div_eq_mul_inv, hs]
  have hB : sampleSize g a ≤ 200000*a^2 := by
    unfold sampleSize
    have hb := mul_le_mul hga (show a+1 ≤ 2*a by linarith) (show 0 ≤ a+1 by positivity) ha0.le
    nlinarith only [hb]
  have hxiBound : 2*sampleSize g a*(1000*g) ≤ 400000000*a^3 := by
    have hBm := mul_le_mul hB (show 1000*g ≤ 1000*a by linarith)
      (show 0 ≤ 1000*g by positivity) (show 0 ≤ 200000*a^2 by positivity)
    nlinarith only [hBm]
  have ha2 : a ≤ a^2 := by nlinarith only [mul_nonneg ha0.le (sub_nonneg.mpr ha)]
  have ha3 : a^2 ≤ a^3 := by nlinarith only [mul_nonneg (sq_nonneg a) (sub_nonneg.mpr ha)]
  have hs0 : 0 < sampleSlack g := sampleSlack_pos hg0
  have hxi0 := pairSlack_pos hg ha
  have hB0 : 0 ≤ sampleSize g a := by linarith [sampleSize_large hg ha]
  have hX : 1+sampleSize g a+(sampleSlack g)⁻¹+(pairSlack g a)⁻¹ ≤ 10^9*a^3 := by
    rw [hs,hxi]
    nlinarith only [hB,hxiBound,ha,ha2,ha3,hga]
  unfold samplerThreshold
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ C*(10^9*a^3)^2 := by gcongr
    _ = _ := by ring

private lemma tower_threshold {C g : ℝ} (hC : 0 < C) {i : ℕ}
    (hg : 1 ≤ g) (hga : g ≤ (powTower i : ℝ))
    (h0 : C*10^18/Real.log 2 ≤ (powTower i : ℝ)) :
    samplerThreshold C g (powTower i) ≤ (powTower (i+4) : ℝ) := by
  let a : ℝ := powTower i
  have ha : 1 ≤ a := hg.trans hga
  have ha0 : 0 < a := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : C*10^18 ≤ a^2 * Real.log 2 := by
    apply ((div_le_iff₀ hlog2).1 h0).trans
    apply mul_le_mul_of_nonneg_right _ hlog2.le
    nlinarith only [mul_nonneg ha0.le (sub_nonneg.mpr ha)]
  calc
    _ ≤ Real.exp (C*10^18*a^6) := threshold_poly hC hg hga
    _ ≤ Real.exp ((powTower (i+3) : ℝ)*Real.log 2) := by
      apply Real.exp_le_exp.mpr
      have h1 := mul_le_mul_of_nonneg_right hc (show 0 ≤ a^6 by positivity)
      have h2 := mul_le_mul_of_nonneg_right (tower_step_power i) hlog2.le
      change a^8*Real.log 2 ≤ _ at h2
      calc
        _ ≤ a^2*Real.log 2*a^6 := h1
        _ = a^8*Real.log 2 := by ring
        _ ≤ _ := h2
    _ = _ := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      change (2 : ℝ)^powTower (i+3) = ((2^powTower (i+3) : ℕ) : ℝ)
      norm_cast

private noncomputable def phaseGain (j : ℕ) : ℝ := 1+j*stepGain

private lemma phaseGain_lower (j : ℕ) : 1 ≤ phaseGain j := by
  unfold phaseGain
  linarith only [mul_nonneg (Nat.cast_nonneg j) stepGain_pos.le]

private lemma phaseGain_le_tower (L j : ℕ) : phaseGain j ≤ (powTower (L+4*j) : ℝ) := by
  refine (show phaseGain j ≤ (L+4*j : ℕ)+(1 : ℝ) from ?_).trans (tower_cast_ge (L+4*j))
  unfold phaseGain
  push_cast
  have h := mul_le_mul_of_nonneg_left (show stepGain ≤ 1 by norm_num [stepGain]) (Nat.cast_nonneg j)
  linarith only [h,(Nat.cast_nonneg L : (0 : ℝ) ≤ L),(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

private lemma iterated_bound {C : ℝ} (hC : 0 < C) (hSampler : CanSample C)
    (L : ℕ) (hL : 200 ≤ (L : ℝ)) (hL' : C*10^18/Real.log 2 ≤ (L : ℝ)) (j : ℕ) :
    HasForwardBound (phaseGain j) (powTower (L+4*j)) := by
  induction j with
  | zero =>
    simpa only [phaseGain, Nat.cast_zero, zero_mul, add_zero, Nat.mul_zero] using
      bound_mono_shift (by norm_num : (0 : ℝ) < 1)
        ((by norm_num : (1 : ℝ) ≤ 200).trans (hL.trans (by linarith [tower_cast_ge L])))
        (by norm_num : (0 : ℝ) ≤ 1) one_one_bound
  | succ j ih =>
    let i := L+4*j
    let a : ℝ := powTower i
    let g := phaseGain j
    have hi : (L : ℝ) ≤ a := by
      have hLnum : L ≤ i := by unfold i; omega
      have h' : (L : ℝ) ≤ (i : ℝ) := by exact_mod_cast hLnum
      exact h'.trans (by linarith [tower_cast_ge i])
    have ha200 := hL.trans hi
    have hg := phaseGain_lower j
    have hga : g ≤ a := phaseGain_le_tower L j
    have ha1 : 1 ≤ a := by linarith
    have hbig : a^2 ≤ (powTower (i+4) : ℝ) :=
      (tower_cast_square i).trans (tower_cast_mono (by omega : i+1 ≤ i+4))
    have hcmp : 100*(a+1) ≤ a^2 := by nlinarith [sq_nonneg (a-200)]
    have ha'1 : 4*a ≤ (powTower (i+4) : ℝ) := (by linarith only [hcmp,ha200] : 4*a ≤ a^2).trans hbig
    have ha'2 : 100*(g+1) ≤ (powTower (i+4) : ℝ) := (by linarith only [hcmp,hga] :
      100*(g+1) ≤ a^2).trans hbig
    have hsam := tower_threshold hC hg hga (hL'.trans hi)
    have hNext := bound_step hSampler hg ha1 ha'1 ha'2 hsam ih
    have hInd : i+4 = L+4*(j+1) := by unfold i; omega
    have hGain : g+stepGain = phaseGain (j+1) := by
      dsimp [g, phaseGain]
      push_cast
      ring
    rwa [hInd,hGain] at hNext

end QuasiKernelBounds.Forward

namespace QuasiKernelBounds

open BorelGraphMission Forward

/-- The mean forward-set bound follows from the disjoint-class sampling lemma. -/
theorem forwardSetMean_of_sampler (hSampler : HasDisjointClassSampler) :
    ∃ c d₀ : ℝ, 0 < c ∧ 0 < d₀ ∧
      ∀ (n k : ℕ) (D : Digraph (Fin n)) (label : Fin n → Fin k),
        0 < n → IsOriented D → ProperLabeling D label → Function.Surjective label →
        ∀ b : ℝ, d₀ ≤ b → meanUnderlyingDegree D ≤ b →
          c * (n : ℝ) * (iterLogFactor b : ℝ) / b ≤ meanForwardSet D label ∧
            ∃ S : Finset (Fin n), InducedAcyclic D S ∧
              c * (n : ℝ) * (iterLogFactor b : ℝ) / b ≤ (S.card : ℝ) := by
  obtain ⟨C,hC,hSam⟩ := hSampler
  let K := max 200 (C*10^18/Real.log 2)
  let L : ℕ := ⌈K⌉₊
  have hL : 200 ≤ (L : ℝ) := (le_max_left _ _).trans (Nat.le_ceil K)
  have hL' : C*10^18/Real.log 2 ≤ (L : ℝ) := (le_max_right _ _).trans (Nat.le_ceil K)
  let d₀ := (powTower (2*(L+6)) : ℝ)+1
  let c := stepGain/32
  have hd₀ : 0 < d₀ := by positivity
  refine ⟨c,d₀,div_pos stepGain_pos (by norm_num),hd₀,?_⟩
  intro n k D lab hn hD hlab _ b hb hmean
  let ell := iterLogFactor b
  have hb0 : 0 < b := hd₀.trans_le hb
  have hell : 2*(L+6) ≤ ell := by
    by_contra! h
    have ht := le_tower_of_iterLogFactor_le (k := 2*(L+6)) (by omega : ell ≤ 2*(L+6)+1)
    dsimp [d₀] at hb
    linarith
  let j := (ell - (L+2))/4
  have hI : L+4*j+1 < ell := by
    unfold j
    omega
  have hj : ell ≤ 16*j := by
    unfold j
    omega
  have hta : (powTower (L+4*j) : ℝ) ≤ b := by
    by_contra! h
    exact (not_le_of_gt hI) (iterLogFactor_le_of_le_tower h.le)
  let a : ℝ := powTower (L+4*j)
  let g := phaseGain j
  let d := meanUnderlyingDegree D
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
  have ha : 0 < a := by
    dsimp [a]
    exact_mod_cast powTower_pos (L+4*j)
  have hd' : d = 2*arcCount D/(n : ℝ) := by
    simpa only [d,Fintype.card_fin] using mean_degree_eq D hD
  have hd : 0 ≤ d := by rw [hd']; exact div_nonneg (mul_nonneg (by norm_num) (arcCount_nonneg D)) hn0.le
  have hm : d*(n : ℝ) = 2*arcCount D := by
    rw [hd',div_mul_cancel₀ _ hn0.ne']
  have hBase := iterated_bound hC hSam L hL hL' j n k D lab hD hlab
  change g*(n : ℝ)^2/(2*arcCount D+a*n) ≤ meanForwardSet D lab at hBase
  rw [quotient_by_degree _ _ _ _ _ hn0 hm] at hBase
  have hG : (stepGain/16)*(ell : ℝ) ≤ g := by
    have hj' : (ell : ℝ) ≤ 16*(j : ℝ) := by exact_mod_cast hj
    have hmul := mul_le_mul_of_nonneg_left hj' (div_nonneg stepGain_pos.le (by norm_num : (0 : ℝ) ≤ 16))
    unfold g phaseGain
    nlinarith only [hmul]
  have hF : c*(n : ℝ)*(ell : ℝ)/b ≤ meanForwardSet D lab := by
    calc
      _ = ((stepGain/16)*(ell : ℝ))*(n : ℝ)/(2*b) := by unfold c; ring
      _ ≤ g*(n : ℝ)/(2*b) := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hG hn0.le) (by positivity)
      _ ≤ g*(n : ℝ)/(d+a) := by
        have hg : 0 ≤ g := zero_le_one.trans (phaseGain_lower j)
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        linarith only [hmean,hta]
      _ ≤ _ := hBase
  exact ⟨hF, lower_bound_acyclic D lab hF⟩

end QuasiKernelBounds




