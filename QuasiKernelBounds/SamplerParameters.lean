import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace QuasiKernelBounds

noncomputable def samplerExponent : ℝ := 400000

/-- Numerical parameters for sampling with independent, disjoint local bins. -/
structure SamplerParameters (T eta xi : ℝ) (D : ℕ) where
  beta : ℝ
  eps : ℝ
  lambda : ℝ
  proposal : ℝ
  K : ℕ
  cap : ℕ
  bins : ℕ
  beta_eq : beta = eta / 100
  beta_pos : 0 < beta
  beta_le : beta ≤ 1 / 100
  K_pos : 0 < K
  bins_pos : 0 < bins
  lambda_pos : 0 < lambda
  lambda_upper : ∀ m : ℕ, 0 < m → m ≤ cap →
    lambda ≤ Real.log (1 + (m : ℝ)) / (12 * (m : ℝ))
  eps_pos : 0 < eps
  proposal_pos : 0 < proposal
  proposal_le : proposal ≤ 1
  candidate_rate : proposal / (bins : ℝ) = (K : ℝ) / (D : ℝ)
  collision_eq : eps * (D : ℝ) * proposal = beta / 100
  cap_bound : (K : ℝ) + 2 ≤ beta * (cap : ℝ) / 2
  heavy_bound : 4 * (T / (D : ℝ)) ≤ eps
  raw_bound : 4 * (T / (D : ℝ)) ≤ (1 - beta) * ((K : ℝ) / (D : ℝ)) * lambda
  pair_bound : (1 + 1 / ((bins : ℝ) * lambda^2)) / (1 - beta)^2 ≤ 1 + eta
  same_bound : 1 / ((bins : ℝ) * lambda^2 * (1 - beta)^2) ≤ xi

private theorem log_ratio_antitone {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    Real.log (1 + y) / y ≤ Real.log (1 + x) / x := by
  have hy := hx.trans_le hxy
  let t := x / y
  have ht : 0 ≤ t := div_nonneg hx.le hy.le
  have ht₁ : t ≤ 1 := (div_le_one hy).mpr hxy
  have hty : t * y = x := div_mul_cancel₀ _ hy.ne'
  have hlog := strictConcaveOn_log_Ioi.concaveOn.2
    (show (1 + y : ℝ) ∈ Set.Ioi 0 from Set.mem_Ioi.mpr (by positivity))
    (show (1 : ℝ) ∈ Set.Ioi 0 from by norm_num) ht (sub_nonneg.mpr ht₁)
    (show t + (1-t) = 1 by ring)
  simp only [smul_eq_mul, Real.log_one, mul_zero, add_zero] at hlog
  have harg : t * (1 + y) + (1 - t) * 1 = 1 + x := by
    nlinarith only [hty]
  rw [harg] at hlog
  apply (div_le_div_iff₀ hy hx).mpr
  have hmul := mul_le_mul_of_nonneg_right hlog hy.le
  rwa [show t * Real.log (1 + y) * y = Real.log (1 + y) * x by
    rw [mul_comm t, mul_assoc, hty]] at hmul

private theorem sampler_pair_estimates {beta xi z : ℝ}
    (hb : 0 < beta) (hb₁ : beta ≤ 1/100) (hxi : 0 < xi)
    (hzβ : 100 * beta⁻¹ ≤ z) (hzξ : 100 * xi⁻¹ ≤ z) :
    (1 + 1/z) / (1-beta)^2 ≤ 1 + 100*beta ∧
      1/(z*(1-beta)^2) ≤ xi := by
  have hz : 0 < z := (show 0 < 100 * beta⁻¹ by positivity).trans_le hzβ
  have hbGap : 0 < 1-beta := by linarith
  have hzβ' : 1/z ≤ beta/100 := by
    have hm := mul_le_mul_of_nonneg_right hzβ hb.le
    rw [mul_assoc, inv_mul_cancel₀ hb.ne', mul_one] at hm
    apply (div_le_iff₀ hz).mpr
    linarith only [hm]
  have hzξ' : 1/z ≤ xi/100 := by
    have hm := mul_le_mul_of_nonneg_right hzξ hxi.le
    rw [mul_assoc, inv_mul_cancel₀ hxi.ne', mul_one] at hm
    apply (div_le_iff₀ hz).mpr
    linarith only [hm]
  have hinv : 1/(1-beta)^2 ≤ 1+3*beta := by
    apply (div_le_iff₀ (sq_pos_of_pos hbGap)).mpr
    have h₁ : 0 ≤ beta * (1-5*beta) :=
      mul_nonneg hb.le (by linarith)
    have h₂ : 0 ≤ beta^3 := by positivity
    nlinarith only [h₁,h₂]
  have hprod := mul_le_mul (show 1+1/z ≤ 1+beta/100 by linarith only [hzβ']) hinv
    (by positivity : 0 ≤ 1/(1-beta)^2) (by positivity : 0 ≤ 1+beta/100)
  have hprod' := mul_le_mul hzξ' hinv
    (by positivity : 0 ≤ 1/(1-beta)^2) (by positivity : 0 ≤ xi/100)
  constructor
  · rw [div_eq_mul_one_div]
    refine hprod.trans ?_
    have hbSq := mul_le_mul_of_nonneg_left hb₁ hb.le
    nlinarith only [hb.le,hbSq]
  · rw [show (1 : ℝ) / (z*(1-beta)^2) = (1/z)*(1/(1-beta)^2) by simp only [one_div, mul_inv_rev, mul_comm]]
    refine hprod'.trans ?_
    have hbx := mul_le_mul_of_nonneg_right hb₁ hxi.le
    nlinarith only [hxi.le,hbx]

/-- Fixed numerical bounds for the sampler, with a quadratic exponential threshold. -/
theorem sampler_parameters {T eta xi : ℝ} {D : ℕ}
    (hT : 1 ≤ T) (heta : 0 < eta) (heta₁ : eta ≤ 1) (hxi : 0 < xi) (_hxi₁ : xi ≤ 1)
    (hD : Real.exp (samplerExponent * (1 + T + eta⁻¹ + xi⁻¹)^2) ≤ (D : ℝ)) :
    Nonempty (SamplerParameters T eta xi D) := by
  let β : ℝ := eta / 100
  let X : ℝ := 1 + T + eta⁻¹ + xi⁻¹
  let E : ℝ := 1000 * (T+1) / β
  let R : ℕ := ⌈8 / β⌉₊
  let K : ℕ := ⌈Real.exp E⌉₊
  let cap := R*K
  let lam : ℝ := 8*(T+1)/(K:ℝ)
  let f : ℝ := 100*(β⁻¹+xi⁻¹)/lam^2
  let bins : ℕ := ⌈f⌉₊
  let ε : ℝ := β/(100*(K:ℝ)*(bins:ℝ))
  let p : ℝ := (K:ℝ)*(bins:ℝ)/(D:ℝ)
  have hT₀ : 0 < T := zero_lt_one.trans_le hT
  have hβ : 0 < β := by positivity
  have hβ₁ : β ≤ 1/100 := div_le_div_of_nonneg_right heta₁ (by norm_num)
  have hβinv : β⁻¹ = 100 * eta⁻¹ := by unfold β; field_simp
  have hx₁ : 1 ≤ X := by unfold X; linarith [show 0 ≤ eta⁻¹ by positivity, show 0 ≤ xi⁻¹ by positivity]
  have hx : 0 < X := zero_lt_one.trans_le hx₁
  have hTₓ : T + 1 ≤ X := by
    unfold X
    have he : 0 ≤ eta⁻¹ := by positivity
    have hξ : 0 ≤ xi⁻¹ := by positivity
    linarith
  have hηₓ : eta⁻¹ ≤ X := by
    unfold X
    have hξ : 0 ≤ xi⁻¹ := by positivity
    linarith
  have hξₓ : xi⁻¹ ≤ X := by
    unfold X
    have he : 0 ≤ eta⁻¹ := by positivity
    linarith
  have hE : 0 < E := by positivity
  have hEₓ : E ≤ 100000 * X^2 := by
    have hmul := mul_le_mul hTₓ hηₓ (by positivity : 0 ≤ eta⁻¹) hx.le
    rw [show E = 100000*(T+1)*eta⁻¹ by unfold E; rw [div_eq_mul_inv,hβinv]; ring]
    nlinarith only [hmul]
  have hRlower : 8/β ≤ (R:ℝ) := Nat.le_ceil _
  have hRupper : (R:ℝ) ≤ 9/β := by
    have hh := Nat.ceil_lt_add_one (show 0 ≤ 8/β by positivity)
    change (R:ℝ) < 8/β+1 at hh
    have hβaux : (1:ℝ) ≤ 1/β := (le_div_iff₀ hβ).mpr (by linarith only [hβ₁])
    calc
      (R:ℝ) ≤ 8/β+1 := hh.le
      _ ≤ 8/β+1/β := add_le_add_right hβaux _
      _ = 9/β := by ring
  have hR₁ : (1:ℝ) ≤ (R:ℝ) := ((le_div_iff₀ hβ).mpr (by linarith only [hβ₁])).trans hRlower
  have hKlower : Real.exp E ≤ (K:ℝ) := Nat.le_ceil _
  have hExp₁ : 1 ≤ Real.exp E := Real.one_le_exp hE.le
  have hK₁ : (1:ℝ) ≤ (K:ℝ) := hExp₁.trans hKlower
  have hK : 0 < (K:ℝ) := zero_lt_one.trans_le hK₁
  have hKupper : (K:ℝ) ≤ 2*Real.exp E := by
    have hh := Nat.ceil_lt_add_one (Real.exp_nonneg E)
    change (K:ℝ) < Real.exp E + 1 at hh
    linarith only [hh,hExp₁]
  have hlam : 0 < lam := by positivity
  have hlaminv : lam⁻¹ ≤ (K:ℝ) := by
    have heq : lam⁻¹ = (K:ℝ)/(8*(T+1)) := by unfold lam; field_simp
    rw [heq]
    exact div_le_self hK.le (by linarith only [hT])
  have hlamsq : (lam^2)⁻¹ ≤ (K:ℝ)^2 := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ (by positivity) hlaminv 2
  have hf : 0 < f := by positivity
  have hfupper : f ≤ 10100 * X * (K:ℝ)^2 := by
    have hsum : β⁻¹ + xi⁻¹ ≤ 101*X := by rw [hβinv]; linarith only [hηₓ,hξₓ]
    have hmul := mul_le_mul hsum hlamsq (by positivity : 0 ≤ (lam^2)⁻¹)
      (show 0 ≤ 101*X by positivity)
    unfold f
    rw [div_eq_mul_inv]
    nlinarith only [hmul]
  have hflower : f ≤ (bins:ℝ) := Nat.le_ceil _
  have hb : 0 < (bins:ℝ) := hf.trans_le hflower
  have hbupper : (bins:ℝ) ≤ 20000 * X * (K:ℝ)^2 := by
    have hh := Nat.ceil_lt_add_one hf.le
    change (bins:ℝ) < f+1 at hh
    have haux : 1 ≤ X*(K:ℝ)^2 := by
      simpa only [one_mul] using mul_le_mul hx₁ (one_le_pow₀ hK₁)
        (zero_le_one : (0:ℝ) ≤ 1) hx.le
    nlinarith only [hh,hfupper,haux]
  have hε : 0 < ε := by positivity
  have hDp : 0 < (D:ℝ) := (Real.exp_pos _).trans_le hD
  have hp : 0 < p := by positivity
  have hSize : 4*T/ε ≤ (D:ℝ) := by
    have hcoef : 400*T*β⁻¹ ≤ 40000*X^2 := by
      have htₓ : T ≤ X := by linarith only [hTₓ]
      have hm := mul_le_mul htₓ hηₓ (by positivity : 0 ≤ eta⁻¹) hx.le
      rw [hβinv]
      nlinarith only [hm]
    have hnum : (6400000000:ℝ) ≤ Real.exp 34 := by
      have htwo : (2:ℝ) ≤ Real.exp 1 := by
        exact (by norm_num : (2:ℝ) = 1 + 1) ▸ Real.add_one_le_exp (1:ℝ)
      have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) htwo 34
      rw [← Real.exp_nat_mul] at hh
      norm_num at hh ⊢
      linarith only [hh]
    have hXexp : X^3 ≤ Real.exp (3*X) := by
      have hx' := Real.add_one_le_exp X
      have hh := pow_le_pow_left₀ hx.le (show X ≤ Real.exp X by linarith only [hx']) 3
      simpa only [← Real.exp_nat_mul, Nat.cast_ofNat] using hh
    have hKexp : (K:ℝ)^3 ≤ 8*Real.exp (3*E) := by
      have hh := pow_le_pow_left₀ hK.le hKupper 3
      rw [mul_pow, ← Real.exp_nat_mul] at hh
      norm_num at hh ⊢
      exact hh
    have hXsq : X ≤ X^2 := by nlinarith only [mul_le_mul_of_nonneg_left hx₁ hx.le]
    have hXsq₁ : 1 ≤ X^2 := hx₁.trans hXsq
    calc
      4*T/ε = (400*T*β⁻¹)*((K:ℝ)*(bins:ℝ)) := by unfold ε; field_simp; ring
      _ ≤ (40000*X^2)*((K:ℝ)*(bins:ℝ)) :=
        mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ ≤ (40000*X^2)*((K:ℝ)*(20000*X*(K:ℝ)^2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbupper hK.le) (by positivity)
      _ = 800000000 * X^3 * (K:ℝ)^3 := by ring
      _ ≤ 800000000 * X^3 * (8*Real.exp (3*E)) :=
        mul_le_mul_of_nonneg_left hKexp (by positivity)
      _ = 6400000000 * X^3 * Real.exp (3*E) := by ring
      _ ≤ Real.exp 34 * Real.exp (3*X) * Real.exp (3*E) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hnum hXexp (by positivity) (Real.exp_nonneg _)) (Real.exp_nonneg _)
      _ = Real.exp (34+3*X+3*E) := by rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (samplerExponent * X^2) := by
        apply Real.exp_le_exp.mpr
        unfold samplerExponent
        nlinarith only [hEₓ,hXsq,hXsq₁]
      _ ≤ (D:ℝ) := hD
  have hp₁ : p ≤ 1 := by
    have hKb : (K:ℝ)*(bins:ℝ) ≤ 4*T/ε := by
      have hcoef : (1:ℝ) ≤ 400*T*β⁻¹ := by
        rw [← div_eq_mul_inv]
        exact (le_div_iff₀ hβ).mpr (by linarith only [hT,hβ₁])
      have hm := mul_le_mul_of_nonneg_right hcoef (show 0 ≤ (K:ℝ)*(bins:ℝ) by positivity)
      rw [one_mul, show (400*T*β⁻¹)*((K:ℝ)*(bins:ℝ)) = 4*T/ε by unfold ε; field_simp; ring] at hm
      exact hm
    exact (div_le_one hDp).mpr (hKb.trans hSize)
  have hCap₁ : (K:ℝ) ≤ (cap:ℝ) := by
    change (K:ℝ) ≤ (↑(R*K):ℝ)
    rw [Nat.cast_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hR₁ hK.le
  have hCap : 0 < (cap:ℝ) := hK.trans_le hCap₁
  have hlamCap : lam * (12*(cap:ℝ)) ≤ Real.log (1+(cap:ℝ)) := by
    have hlog : E ≤ Real.log (1+(cap:ℝ)) := by
      rw [← Real.log_exp E]
      exact Real.log_le_log (Real.exp_pos _) (by linarith only [hCap₁,hKlower])
    have hmul := mul_le_mul_of_nonneg_left hRupper (show 0 ≤ 96*(T+1) by positivity)
    calc
      _ = 96*(T+1)*(R:ℝ) := by
        simp only [lam,cap,Nat.cast_mul]
        field_simp
        ring
      _ ≤ 96*(T+1)*(9/β) := hmul
      _ ≤ E := by
        have hh : 0 ≤ (T+1)/β := by positivity
        unfold E
        linarith only [show 96*(T+1)*(9/β) = 864*((T+1)/β) by ring,
          show 1000*(T+1)/β = 1000*((T+1)/β) by ring, hh]
      _ ≤ _ := hlog
  have hz : 100*(β⁻¹+xi⁻¹) ≤ (bins:ℝ)*lam^2 :=
    (div_le_iff₀ (sq_pos_of_pos hlam)).mp hflower
  have hzβ : 100*β⁻¹ ≤ (bins:ℝ)*lam^2 := by
    have h := show 0 ≤ xi⁻¹ by positivity
    linarith only [hz,h]
  have hzξ : 100*xi⁻¹ ≤ (bins:ℝ)*lam^2 := by
    have h := show 0 ≤ β⁻¹ by positivity
    linarith only [hz,h]
  obtain ⟨hpair,hsame⟩ := sampler_pair_estimates hβ hβ₁ hxi hzβ hzξ
  refine ⟨⟨β,ε,lam,p,K,cap,bins,rfl,hβ,hβ₁,by exact_mod_cast hK,by exact_mod_cast hb,hlam,
    ?_,hε,hp,hp₁,?_,?_,?_,?_,?_,?_,hsame⟩⟩
  · intro m hm hmc
    have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
    have hmc' : (m:ℝ) ≤ (cap:ℝ) := by exact_mod_cast hmc
    have hh := log_ratio_antitone hm' hmc'
    have hcap' := (le_div_iff₀ (by positivity : 0 < 12*(cap:ℝ))).mpr hlamCap
    calc
      lam ≤ Real.log (1+(cap:ℝ))/(12*(cap:ℝ)) := hcap'
      _ = (Real.log (1+(cap:ℝ))/(cap:ℝ))/12 := by ring
      _ ≤ (Real.log (1+(m:ℝ))/(m:ℝ))/12 :=
        div_le_div_of_nonneg_right hh (by norm_num)
      _ = _ := by ring
  · unfold p
    field_simp
  · unfold ε p
    field_simp
  · have hm := mul_le_mul_of_nonneg_right hRlower (show 0 ≤ β*(K:ℝ)/2 by positivity)
    have hdiv : 8/β*(β*(K:ℝ)/2) = 4*(K:ℝ) := by field_simp; ring
    rw [hdiv] at hm
    change (K:ℝ)+2 ≤ β*(↑(R*K):ℝ)/2
    rw [Nat.cast_mul]
    nlinarith only [hm,hK₁]
  · rw [← mul_div_assoc]
    exact (div_le_iff₀ hDp).mpr ((div_le_iff₀ hε).mp hSize |>.trans_eq (mul_comm _ _))
  · have hh : 4*T ≤ (1-β)*8*(T+1) := by
      have hm := mul_le_mul_of_nonneg_right hβ₁ (show 0 ≤ T+1 by positivity)
      nlinarith only [hm,hT]
    have hd := div_le_div_of_nonneg_right hh hDp.le
    convert hd using 1 <;> (try unfold lam) <;> field_simp <;> ring
  · have heq : 100*β = eta := by unfold β; ring
    simpa only [heq] using hpair

end QuasiKernelBounds
