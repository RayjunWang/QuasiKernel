import QuasiKernelBounds.ForwardCore

set_option autoImplicit false

open scoped BigOperators

namespace QuasiKernelBounds

universe u v

lemma flatMean_sum {Ω : Type u} {ι : Type v} [Fintype Ω]
    (S : Finset ι) (f : ι → Ω → ℝ) :
    flatMean (fun x => ∑ i ∈ S, f i x) = ∑ i ∈ S, flatMean (f i) := by
  simp only [flatMean]
  rw [← Finset.sum_div, Finset.sum_comm]

lemma exists_ge_flatMean {Ω : Type u} [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ) :
    ∃ x, flatMean f ≤ f x := by
  obtain ⟨x, _, hx⟩ := Finset.exists_max_image (Finset.univ : Finset Ω) f Finset.univ_nonempty
  refine ⟨x, ?_⟩
  rw [← flatMean_const (Ω := Ω) (f x)]
  exact flatMean_mono fun y => hx y (Finset.mem_univ y)

namespace Forward

open BorelGraphMission

variable {V : Type u} [LinearOrder V] [Fintype V]

/-- The element of a nonempty set with the least permuted priority. -/
noncomputable def priorityMin (π : Equiv.Perm V) (S : Finset V) (hS : S.Nonempty) : V :=
  π.symm ((S.image π).min' (hS.image π))

lemma priorityMin_mem (π : Equiv.Perm V) (S : Finset V) (hS : S.Nonempty) :
    priorityMin π S hS ∈ S := by
  obtain ⟨x, hx, he⟩ := Finset.mem_image.mp (Finset.min'_mem (S.image π) (hS.image π))
  have he' := congrArg π.symm he
  have heq : x = priorityMin π S hS := by simpa [priorityMin] using he'
  exact heq ▸ hx

lemma priorityMin_le (π : Equiv.Perm V) (S : Finset V) (hS : S.Nonempty)
    {x : V} (hx : x ∈ S) : π (priorityMin π S hS) ≤ π x := by
  unfold priorityMin
  rw [Equiv.apply_symm_apply]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem π hx)

lemma priorityMin_unique (π : Equiv.Perm V) (S : Finset V) (hS : S.Nonempty)
    {x : V} (hx : x ∈ S) (h : ∀ y ∈ S, π x ≤ π y) : priorityMin π S hS = x :=
  π.injective ((priorityMin_le π S hS hx).antisymm (h _ (priorityMin_mem π S hS)))

lemma priorityMin_of_subset (π : Equiv.Perm V) {S T : Finset V}
    (hs : S.Nonempty) (ht : T.Nonempty) (hST : S ⊆ T)
    (h : priorityMin π T ht ∈ S) : priorityMin π S hs = priorityMin π T ht :=
  priorityMin_unique π S hs h fun y hy => priorityMin_le π T ht (hST hy)

private lemma swap_mem (S : Finset V) {x y : V} (hx : x ∈ S) (hy : y ∈ S) (z : V) :
    Equiv.swap x y z ∈ S ↔ z ∈ S := by
  by_cases hzx : z = x
  · subst z; simp [hx, hy]
  · by_cases hzy : z = y
    · subst z; simp [hx, hy]
    · simp [Equiv.swap_apply_of_ne_of_ne hzx hzy]

private def transPriority (q : Equiv.Perm V) : Equiv.Perm (Equiv.Perm V) where
  toFun p := q.trans p
  invFun p := q.symm.trans p
  left_inv p := by ext x; simp
  right_inv p := by ext x; simp

private lemma priorityMin_swap (π : Equiv.Perm V) (S : Finset V) (hS : S.Nonempty)
    {x y : V} (hx : x ∈ S) (hy : y ∈ S) :
    priorityMin ((Equiv.swap x y).trans π) S hS =
      Equiv.swap x y (priorityMin π S hS) := by
  apply priorityMin_unique
  · exact (swap_mem S hx hy _).2 (priorityMin_mem π S hS)
  · intro z hz
    simp only [Equiv.trans_apply, Equiv.swap_apply_self]
    exact priorityMin_le π S hS ((swap_mem S hx hy z).2 hz)

private lemma priorityMin_mean_same (S : Finset V) (hS : S.Nonempty)
    {x y : V} (hx : x ∈ S) (hy : y ∈ S) :
    flatMean (fun π : Equiv.Perm V => if priorityMin π S hS = x then (1 : ℝ) else 0) =
      flatMean (fun π : Equiv.Perm V => if priorityMin π S hS = y then (1 : ℝ) else 0) := by
  let f := fun π : Equiv.Perm V => if priorityMin π S hS = x then (1 : ℝ) else 0
  have h := flatMean_equiv (transPriority (Equiv.swap x y)) f
  rw [← h]
  apply congrArg flatMean
  funext π
  dsimp [f, transPriority]
  rw [priorityMin_swap π S hS hx hy]
  have he : Equiv.swap x y (priorityMin π S hS) = x ↔ priorityMin π S hS = y := by
    have hxy : Equiv.swap x y y = x := Equiv.swap_apply_right x y
    exact ⟨fun h => (Equiv.swap x y).injective (h.trans hxy.symm),
      fun h => h.symm ▸ hxy⟩
  exact if_congr he rfl rfl

lemma priorityMin_mean_eq (S : Finset V) (hS : S.Nonempty) {x : V} (hx : x ∈ S) :
    flatMean (fun π : Equiv.Perm V => if priorityMin π S hS = x then (1 : ℝ) else 0) =
      1 / (S.card : ℝ) := by
  let v := fun z : V => flatMean (fun π : Equiv.Perm V =>
    if priorityMin π S hS = z then (1 : ℝ) else 0)
  have hS' : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hS
  have he : (∑ z ∈ S, v z) = 1 := by
    dsimp [v]
    rw [← flatMean_sum]
    trans flatMean (fun _ : Equiv.Perm V => (1 : ℝ))
    · apply congrArg flatMean
      funext π
      simp [priorityMin_mem π S hS, eq_comm]
    · exact flatMean_const _
  have he' : (∑ z ∈ S, v z) = (S.card : ℝ) * v x := by
    calc
      _ = ∑ y ∈ S, v x := Finset.sum_congr rfl fun y hy => priorityMin_mean_same S hS hy hx
      _ = _ := by simp [nsmul_eq_mul]
  apply (eq_div_iff hS'.ne').2
  rw [mul_comm]
  exact he'.symm.trans he

lemma priorityMin_mean_mem (S : Finset V) (hS : S.Nonempty) {T : Finset V} (hTS : T ⊆ S) :
    flatMean (fun π : Equiv.Perm V => if priorityMin π S hS ∈ T then (1 : ℝ) else 0) =
      (T.card : ℝ) / (S.card : ℝ) := by
  have he (π : Equiv.Perm V) : (if priorityMin π S hS ∈ T then (1 : ℝ) else 0) =
      ∑ z ∈ T, if priorityMin π S hS = z then (1 : ℝ) else 0 := by
    simp [eq_comm]
  simp_rw [he]
  rw [flatMean_sum]
  calc
    _ = ∑ z ∈ T, (1 : ℝ) / S.card :=
      Finset.sum_congr rfl fun z hz => priorityMin_mean_eq S hS (hTS hz)
    _ = _ := by simp [nsmul_eq_mul, div_eq_mul_inv]

end Forward
end QuasiKernelBounds
