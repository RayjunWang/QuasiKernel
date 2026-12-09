import QuasiKernelBounds.SamplerLaw
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

set_option autoImplicit false

open scoped BigOperators

namespace QuasiKernelBounds.FiniteLaw

universe u v

variable {Ω : Type u} [Fintype Ω]

lemma mean_le_on_support (law : FiniteLaw Ω) {f g : Ω → ℝ}
    (h : ∀ ω, 0 < law.mass ω → f ω ≤ g ω) : law.mean f ≤ law.mean g := by
  apply Finset.sum_le_sum
  intro ω _
  rcases eq_or_lt_of_le (law.nonneg ω) with he | hp
  · simp [← he]
  · exact mul_le_mul_of_nonneg_left (h ω hp) hp.le

lemma mean_sub (law : FiniteLaw Ω) (f g : Ω → ℝ) :
    law.mean (fun ω => f ω - g ω) = law.mean f - law.mean g := by
  simp [mean, mul_sub, Finset.sum_sub_distrib]

lemma mean_sum (law : FiniteLaw Ω) {ι : Type v} (s : Finset ι) (f : ι → Ω → ℝ) :
    law.mean (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, law.mean (f i) := by
  simp only [mean, Finset.mul_sum]
  exact Finset.sum_comm

lemma mean_sq_div (law : FiniteLaw Ω) (x z : Ω → ℝ) (hz : ∀ ω, 0 ≤ z ω)
    (hzero : ∀ ω, z ω = 0 → x ω = 0) :
    law.mean x ^ 2 / law.mean z ≤ law.mean (fun ω => x ω ^ 2 / z ω) := by
  have h :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.univ : Finset Ω)
      (r := fun ω => law.mass ω * x ω)
      (f := fun ω => law.mass ω * (x ω ^ 2 / z ω))
      (g := fun ω => law.mass ω * z ω)
      (fun ω _ => mul_nonneg (law.nonneg ω) (div_nonneg (sq_nonneg _) (hz ω)))
      (fun ω _ => mul_nonneg (law.nonneg ω) (hz ω))
      (fun ω _ => by
        by_cases h0 : z ω = 0
        · simp [h0, hzero ω h0]
        · field_simp
          <;> ring_nf
          <;> rfl)
  exact div_le_of_le_mul₀ (law.mean_nonneg hz)
    (law.mean_nonneg fun ω => div_nonneg (sq_nonneg _) (hz ω)) h

end QuasiKernelBounds.FiniteLaw

namespace QuasiKernelBounds.Forward

noncomputable def stepGain : ℝ := 1 / 1000000

lemma stepGain_pos : 0 < stepGain := by norm_num [stepGain]

noncomputable def sampleSlack (g : ℝ) : ℝ := 1 / (1000 * g)

lemma tangent_aux (x z b : ℝ) (hz : 0 ≤ z) (hzero : z = 0 → x = 0) :
    (2 * x * b - z) ≤ b^2 * (x^2 / z) := by
  rcases eq_or_lt_of_le hz with he | hp
  · simp [← he, hzero he.symm]
  · rw [← mul_div_assoc, le_div_iff₀ hp]
    nlinarith only [sq_nonneg (b*x-z)]

/-- Tangent inequality for the quadratic-over-linear bound after deleting vertices. -/
lemma quotient_tangent (g a n d n' m' : ℝ)
    (hg : 0 ≤ g) (ha : 0 < a) (hd : 0 ≤ d) (hn' : 0 ≤ n') (hm' : 0 ≤ m') :
    g*n/(d+a) - g*n'^2/(2*m'+a*n') ≤
      g/(d+a)^2 * ((2*d+a)*(n-n')-(d*n-2*m')) := by
  have hb : 0 < d+a := by positivity
  let z := 2*m'+a*n'
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hzero : z=0 → n'=0 := by
    intro he
    have hna : 0 ≤ a*n' := mul_nonneg ha.le hn'
    have hz' : 2*m'+a*n' = 0 := he
    rcases mul_eq_zero.mp (show a*n'=0 by linarith) with e | e
    · exact (ha.ne' e).elim
    · exact e
  have ht := tangent_aux n' z (d+a) hz hzero
  have ht' := mul_le_mul_of_nonneg_left ht hg
  have hbd : 0 < (d+a)^2 := by positivity
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hbd).2
  rw [sub_mul]
  have he : (g * n / (d+a)) * (d+a)^2 = g*n*(d+a) := by field_simp <;> ring
  rw [he]
  change g*n*(d+a) - g*n'^2/z*(d+a)^2 ≤ _
  have h₁ : g*(2*n'*(d+a)-z) ≤ g*n'^2/z*(d+a)^2 := by
    calc
       _ ≤ g*((d+a)^2*(n'^2/z)) := ht'
       _ = _ := by ring
  dsimp [z] at *
  linarith only [h₁,
    show g*n*(d+a) - g*(2*n'*(d+a)-(2*m'+a*n')) =
      g*((2*d+a)*(n-n')-(d*n-2*m')) by ring]

/-- Comparing the old and new estimates in a violating graph forces a large degree. -/
lemma violation_dense {g a a' d : ℝ}
    (hg : 1 ≤ g) (ha : 1 ≤ a) (hshift : 4*a ≤ a') (hshift₂ : 100*(g+1) ≤ a')
    (hd : 0 ≤ d) (h : g/(d+a) < (g+stepGain)/(d+a')) :
    a' < 2 * stepGain / g * d ∧ 10000*g < d := by
  have hg0 : 0 < g := by positivity
  have ha' : 0 < a' := by linarith
  have hcross := (div_lt_div_iff₀ (by positivity : 0 < d+a) (by positivity : 0 < d+a')).mp h
  have hsmall : g+stepGain ≤ 2*g := by norm_num [stepGain]; linarith
  have hab : (g+stepGain)*a ≤ g*a'/2 := by
    have h₁ := mul_le_mul_of_nonneg_right hsmall (by positivity : 0 ≤ a)
    have h₂ := mul_le_mul_of_nonneg_left hshift hg0.le
    linarith
  have hmain : a'*g < 2*stepGain*d := by nlinarith only [hcross, hab]
  have hdense : a' < 2 * stepGain / g * d := by
    rw [div_mul_eq_mul_div]
    exact (lt_div_iff₀ hg0).2 hmain
  refine ⟨hdense, ?_⟩
  norm_num [stepGain] at hmain
  have hprod := mul_le_mul_of_nonneg_right hshift₂ hg0.le
  have hgg : g ≤ g^2 := by nlinarith only [mul_nonneg hg0.le (sub_nonneg.2 hg)]
  nlinarith only [hprod, hmain, hgg, hg]

/-- The numerical estimates in the summation over closed neighborhoods. -/
lemma common_lower_of_tangent {n g d a' common : ℝ}
    (hn : 0 < n) (hg : 1 ≤ g) (hd : 10000*g < d) (ha' : 0 ≤ a')
    (hsmall : a' < (2*stepGain / g)*d)
    (ht : n*(d+a')^2/(g+stepGain) <
      n*a'*(2*d+2+a'/2)+2*n*d+2*common) :
    n*d^2/(4*g) < common := by
  have hg0 : 0 < g := by positivity
  have hd0 : 0 < d := by linarith
  have hge : 0 < g+stepGain := add_pos hg0 stepGain_pos
  have hgquarter : (3/4 : ℝ) * (g+stepGain) ≤ g := by norm_num [stepGain]; linarith
  have hnq : 0 ≤ n*d^2 := by positivity
  have hleft' : ((3/4 : ℝ)*(n*d^2))/g ≤ n*(d+a')^2/(g+stepGain) := by

    apply (div_le_div_iff₀ hg0 hge).2
    have h₁ := mul_le_mul_of_nonneg_right hgquarter hnq
    have h₂ : n*d^2 ≤ n*(d+a')^2 := by gcongr; linarith
    have h₃ := mul_le_mul_of_nonneg_right h₂ hg0.le
    nlinarith only [h₁,h₃]
  have hleft : (3/4 : ℝ)*(n*d^2/g) ≤ n*(d+a')^2/(g+stepGain) := by
    simpa only [mul_div_assoc] using hleft'
  have hs : a'*g ≤ 2*stepGain*d := by
    rw [div_mul_eq_mul_div] at hsmall
    exact ((lt_div_iff₀ hg0).mp hsmall).le
  have hsmall' : a' ≤ d := by
    have hgStep : 2*stepGain ≤ g := by norm_num [stepGain]; linarith
    have hstep := mul_le_mul_of_nonneg_right hgStep hd0.le
    exact (mul_le_mul_iff_left₀ hg0).1 (hs.trans (show 2*stepGain*d ≤ d*g by simpa only [mul_comm d g] using hstep))
  have hfactor : 2*d+2+a'/2 ≤ 3*d := by linarith
  have hmid : n*a'*(2*d+2+a'/2) ≤ 6*stepGain*(n*d^2/g) := by
    calc
      _ ≤ n*a'*(3*d) := mul_le_mul_of_nonneg_left hfactor (by positivity)
      _ ≤ (6*stepGain*(n*d^2))/g := by
    
        apply (le_div_iff₀ hg0).2
        have hh := mul_le_mul_of_nonneg_right hs (show 0 ≤ 3*n*d by positivity)
        nlinarith only [hh]
      _ = _ := by ring
  have hright' : 2*n*d ≤ ((1/5000 : ℝ)*(n*d^2))/g := by

    apply (le_div_iff₀ hg0).2
    have hh := mul_le_mul_of_nonneg_right hd.le (show 0 ≤ n*d by positivity)
    nlinarith only [hh]
  have hright : 2*n*d ≤ (1/5000 : ℝ)*(n*d^2/g) := by
    simpa only [mul_div_assoc] using hright'
  have hcoeff : 6*stepGain + 1/5000 ≤ (1/4 : ℝ) := by norm_num [stepGain]
  have hsum := mul_le_mul_of_nonneg_right hcoeff (div_nonneg hnq hg0.le)
  rw [add_mul] at hsum
  have he : n*d^2/(4*g) = (1/4 : ℝ)*(n*d^2/g) := by ring
  nlinarith only [ht,hleft,hmid,hright,hsum,he]


/-- The loss to cross-class arcs dominates the losses incurred in sampling. -/
lemma sampled_ratio_lower {n d g a q B j r : ℝ} (hn : 0 < n) (hd : 0 < d) (hg : 1 ≤ g)
    (ha : 1 ≤ a) (hq : 0 < q) (hB : 100000*g*(a+1) ≤ B)
    (hqlo : B/2 ≤ q*d) (hjlo : (1-sampleSlack g)*(q*n) ≤ j) (hjhi : j ≤ q*n)
    (hr0 : 0 ≤ r)
    (hr : 2*r ≤ (q*n)*(q*d)*(1+sampleSlack g)*(1-1/(8*g))) :
    (g+1/10)*n/d ≤ g*j^2/(2*r+a*j) := by
  have hg0 : 0 < g := by linarith
  have ha0 : 0 < a := by linarith
  let Q := q*n
  let P := q*d
  let s := sampleSlack g
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hP : 0 < P := by dsimp [P]; positivity
  have hs : s*g = 1/1000 := by
    dsimp [s, sampleSlack]
    field_simp
  have hs0 : 0 ≤ s := by dsimp [s, sampleSlack]; positivity
  have hs1 : s ≤ 1/1000 := by
    have hh := mul_le_mul_of_nonneg_left hg hs0
    linarith only [hh, hs]
  have hj0 : 0 < j := (mul_pos (by linarith only [hs1]) hQ).trans_le hjlo
  have hden : 0 < 2*r+a*j := by positivity
  have hctl : 50000*g*a ≤ P := by
    have hh : 0 ≤ g := hg0.le
    change B/2 ≤ P at hqlo
    nlinarith only [hB,hqlo,hh]
  have hpenalty : a*j ≤ Q*P/(50000*g) := by
    apply (le_div_iff₀ (by positivity : 0 < 50000*g)).2
    calc
      a*j*(50000*g) ≤ a*Q*(50000*g) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hjhi ha0.le) (by positivity)
      _ = Q*(50000*g*a) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hctl hQ.le
  have hg8 : 0 < 8*g := by positivity
  have hfrac0 : 0 ≤ 1/(8*g) := by positivity
  have hcoeff : (1+s)*(1-1/(8*g)) + 1/(50000*g) ≤ 1-3/(25*g) := by
    have hgone : (1/(8*g))*g = 1/8 := by field_simp
    have hgtwo : (1/(50000*g))*g = 1/50000 := by field_simp
    have hgthree : (3/(25*g))*g = 3/25 := by field_simp
    have hpos : 0 ≤ s*(1/(8*g))*g := by positivity
    apply (mul_le_mul_iff_left₀ hg0).1
    nlinarith only [hs, hgone, hgtwo, hgthree, hpos]
  have hdenUpper : 2*r+a*j ≤ Q*P*(1-3/(25*g)) := by
    change 2*r ≤ Q*P*(1+s)*(1-1/(8*g)) at hr
    have hh := mul_le_mul_of_nonneg_left hcoeff (mul_nonneg hQ.le hP.le)
    rw [mul_add, ← mul_div_assoc, mul_one, ← mul_assoc] at hh
    linarith only [hr, hpenalty, hh]
  have hnumLower : (g-1/500)*Q^2 ≤ g*j^2 := by
    have hsmall : 0 ≤ (1-s)*Q := mul_nonneg (by linarith only [hs1]) hQ.le
    have hSq : ((1-s)*Q)^2 ≤ j^2 := by gcongr
    have hpoly : g-1/500 ≤ g*(1-s)^2 := by
      nlinarith only [hs, mul_nonneg hg0.le (sq_nonneg s)]
    have h1 := mul_le_mul_of_nonneg_right hpoly (sq_nonneg Q)
    have h2 := mul_le_mul_of_nonneg_left hSq hg0.le
    linarith only [h1,h2, show g*(1-s)^2*Q^2 = g*((1-s)*Q)^2 by ring]
  have grow : (g+1/10)*(1-3/(25*g)) ≤ g-1/500 := by
    have hx : (3/(25*g))*g = 3/25 := by field_simp
    have hp : 0 ≤ 3/(25*g) := by positivity
    nlinarith only [hx,hp]
  have hf : (g+1/10)*n/d* (Q*P*(1-3/(25*g))) = ((g+1/10)*(1-3/(25*g)))*Q^2 := by
    dsimp [Q,P]
    field_simp
    <;> ring
  apply (le_div_iff₀ hden).2
  calc
    _ ≤ (g+1/10)*n/d * (Q*P*(1-3/(25*g))) :=
      mul_le_mul_of_nonneg_left hdenUpper (by positivity)
    _ = _ := hf
    _ ≤ (g-1/500)*Q^2 := mul_le_mul_of_nonneg_right grow (sq_nonneg Q)
    _ ≤ _ := hnumLower

end QuasiKernelBounds.Forward




