import QuasiKernelBounds.ForwardOrder
import QuasiKernelBounds.SamplerProductLaw
import Mathlib.Data.Prod.Lex
import Mathlib.Logic.Equiv.Fin.Basic

set_option autoImplicit false

namespace QuasiKernelBounds.SamplerUniform

open FiniteLaw

abbrev Block (k t : ℕ) := Fin k ⊕ Fin t

def blockId {k t : ℕ} (tag : Fin k → Bool) (bin : Fin k → Fin t) (a : Fin k) :
    Block k t :=
  if tag a then Sum.inl a else Sum.inr (bin a)

/-- Represent a block by its least label. -/
def compress {k : ℕ} {B : Type} [DecidableEq B] (id : Fin k → B) (a : Fin k) : Fin k :=
  (Finset.univ.filter (fun b => id b = id a)).min'
    ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩

theorem id_compress {k : ℕ} {B : Type} [DecidableEq B] (id : Fin k → B) (a : Fin k) :
    id (compress id a) = id a := by
  let s := Finset.univ.filter (fun b => id b = id a)
  have ha : s.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  exact (Finset.mem_filter.mp (Finset.min'_mem s ha)).2

theorem compress_eq_iff {k : ℕ} {B : Type} [DecidableEq B]
    (id : Fin k → B) (a b : Fin k) : compress id a = compress id b ↔ id a = id b := by
  constructor
  · intro h
    rw [← id_compress id a, ← id_compress id b, h]
  · intro h
    simp only [compress, h]

abbrev FineDraw (k t : ℕ) := Block k t → Equiv.Perm (Fin k)

def finePos {k t : ℕ} (id : Fin k → Block k t) (fine : FineDraw k t)
    (a : Fin k) : Fin k :=
  fine (id a) a

private def lexEmbedding {k m : ℕ} {B : Type} (id : Fin k → B)
    (key : Fin k → Fin m) (perm : B → Equiv.Perm (Fin k))
    (hkey : ∀ a b, key a = key b → id a = id b) : Fin k ↪ (Fin m ×ₗ Fin k) where
  toFun a := toLex (key a, perm (id a) a)
  inj' := by
    intro a b h
    have hpair := toLex.injective h
    have hid := hkey a b (congrArg Prod.fst hpair)
    apply (perm (id b)).injective
    simpa only [hid] using congrArg Prod.snd hpair

/-- Order blocks by their sampled coarse rank and labels within each block by
their sampled fine rank. -/
noncomputable def merged {k t : ℕ} (id : Fin k → Block k t) (fine : FineDraw k t)
    (coarse : Equiv.Perm (Fin k)) : Equiv.Perm (Fin k) :=
  rankEmbedding <| lexEmbedding id (fun a => coarse (compress id a)) fine
    (fun a b h => (compress_eq_iff id a b).mp (coarse.injective h))

theorem merged_lt_iff {k t : ℕ} (id : Fin k → Block k t) (fine : FineDraw k t)
    (coarse : Equiv.Perm (Fin k)) (a b : Fin k) :
    merged id fine coarse a < merged id fine coarse b ↔
      coarse (compress id a) < coarse (compress id b) ∨
        (compress id a = compress id b ∧ finePos id fine a < finePos id fine b) := by
  rw [merged, rankEmbedding_lt_iff]
  simp only [lexEmbedding, Function.Embedding.coeFn_mk, Prod.Lex.toLex_lt_toLex,
    Equiv.apply_eq_iff_eq, finePos]

/-- A single permutation representing every sampled within-block order. -/
noncomputable def fineOrder {k t : ℕ} (id : Fin k → Block k t) (fine : FineDraw k t) :
    Equiv.Perm (Fin k) :=
  merged id fine (Equiv.refl _)

theorem fineOrder_lt_iff {k t : ℕ} (id : Fin k → Block k t) (fine : FineDraw k t)
    {a b : Fin k} (h : id a = id b) :
    fineOrder id fine a < fineOrder id fine b ↔ finePos id fine a < finePos id fine b := by
  simpa [fineOrder, (compress_eq_iff _ _ _).mpr h] using
    merged_lt_iff id fine (Equiv.refl _) a b

theorem merged_lt_iff_fineOrder {k t : ℕ} (id : Fin k → Block k t) (fine : FineDraw k t)
    (coarse : Equiv.Perm (Fin k)) (a b : Fin k) :
    merged id fine coarse a < merged id fine coarse b ↔
      coarse (compress id a) < coarse (compress id b) ∨
        (compress id a = compress id b ∧ fineOrder id fine a < fineOrder id fine b) := by
  rw [merged_lt_iff]
  by_cases h : compress id a = compress id b
  · rw [fineOrder_lt_iff id fine ((compress_eq_iff id a b).mp h)]
  · simp [h]

private noncomputable def mergedRaw {k t : ℕ} (id : Fin k → Block k t) (fine : FineDraw k t)
    (coarse : Equiv.Perm (Fin (k + t))) : Equiv.Perm (Fin k) :=
  rankEmbedding <| lexEmbedding id (fun a => coarse (finSumFinEquiv (id a))) fine
    (fun _ _ h => finSumFinEquiv.injective (coarse.injective h))

private theorem mergedRaw_lt_iff {k t : ℕ} (id : Fin k → Block k t) (fine : FineDraw k t)
    (coarse : Equiv.Perm (Fin (k + t))) (a b : Fin k) :
    mergedRaw id fine coarse a < mergedRaw id fine coarse b ↔
      coarse (finSumFinEquiv (id a)) < coarse (finSumFinEquiv (id b)) ∨
        (id a = id b ∧ finePos id fine a < finePos id fine b) := by
  rw [mergedRaw, rankEmbedding_lt_iff]
  simp only [lexEmbedding, Function.Embedding.coeFn_mk, Prod.Lex.toLex_lt_toLex,
    Equiv.apply_eq_iff_eq, finePos]

private theorem flatMean_merged_eq_raw {k t : ℕ} (id : Fin k → Block k t) (fine : FineDraw k t)
    (f : Equiv.Perm (Fin k) → ℝ) :
    flatMean (fun coarse => f (merged id fine coarse)) =
      flatMean (fun coarse => f (mergedRaw id fine coarse)) := by
  classical
  let R := Set.range id
  letI : Fintype R := Fintype.ofFinite R
  let repr : R → Fin k := fun b => Classical.choose b.property
  have hre (b : R) : id (repr b) = b.val := Classical.choose_spec b.property
  let u := (Fintype.equivFin R).symm
  let r (a : Fin k) := u.symm ⟨id a, ⟨a, rfl⟩⟩
  have hr (a : Fin k) : (u (r a)).val = id a := by simp [r]
  let a₁ : R ↪ Fin k := ⟨fun b => compress id (repr b), by
    intro a b hab
    apply Subtype.ext
    simpa only [hre] using (compress_eq_iff id _ _).mp hab⟩
  let a₂ : R ↪ Fin (k + t) := (Function.Embedding.subtype _).trans finSumFinEquiv.toEmbedding
  let e₁ := u.toEmbedding.trans a₁
  let e₂ := u.toEmbedding.trans a₂
  have h₁ (a : Fin k) : e₁ (r a) = compress id a :=
    (compress_eq_iff id _ _).mpr ((hre (u (r a))).trans (hr a))
  have h₂ (a : Fin k) : e₂ (r a) = finSumFinEquiv (id a) :=
    congrArg finSumFinEquiv (hr a)
  have hkey (p : Equiv.Perm (Fin (Fintype.card R))) (a b : Fin k)
      (h : p (r a) = p (r b)) : id a = id b := by
    rw [← hr a, ← hr b, p.injective h]
  let middle (p : Equiv.Perm (Fin (Fintype.card R))) : Equiv.Perm (Fin k) :=
    rankEmbedding (lexEmbedding id (fun a => p (r a)) fine (hkey p))
  have hmiddle (p : Equiv.Perm (Fin (Fintype.card R))) (a b : Fin k) :
      middle p a < middle p b ↔ p (r a) < p (r b) ∨
        (id a = id b ∧ finePos id fine a < finePos id fine b) := by
    simp only [middle, rankEmbedding_lt_iff, lexEmbedding, Function.Embedding.coeFn_mk,
      Prod.Lex.toLex_lt_toLex, finePos]
    exact or_congr Iff.rfl (and_congr ⟨hkey p a b, fun h => by simp [r, h]⟩ Iff.rfl)
  have hl (p : Equiv.Perm (Fin k)) : merged id fine p = middle (restrictOrder e₁ p) := by
    apply perm_ext_of_compare
    intro a b
    rw [merged_lt_iff, hmiddle, restrictOrder_lt_iff, h₁, h₁, compress_eq_iff]
  have hr' (p : Equiv.Perm (Fin (k+t))) : mergedRaw id fine p = middle (restrictOrder e₂ p) := by
    apply perm_ext_of_compare
    intro a b
    rw [mergedRaw_lt_iff, hmiddle, restrictOrder_lt_iff, h₂, h₂]
  simp_rw [hl, hr']
  exact (flatMean_restrictOrder e₁ (f ∘ middle)).trans
    (flatMean_restrictOrder e₂ (f ∘ middle)).symm

private def reindex {I A : Type} (p : Equiv.Perm I) (e : Equiv.Perm A) :
    Equiv.Perm (I → A) where
  toFun f a := e (f (p a))
  invFun f a := e.symm (f (p.symm a))
  left_inv f := by funext a; simp
  right_inv f := by funext a; simp

private def permPrecomp {A : Type} (p : Equiv.Perm A) : Equiv.Perm (Equiv.Perm A) where
  toFun q := p.trans q
  invFun q := p.symm.trans q
  left_inv q := by ext a; simp
  right_inv q := by ext a; simp

private def permPostcomp {A : Type} (p : Equiv.Perm A) : Equiv.Perm (Equiv.Perm A) where
  toFun q := q.trans p
  invFun q := q.trans p.symm
  left_inv q := by ext a; simp
  right_inv q := by ext a; simp

private def blockPerm {k t : ℕ} (p : Equiv.Perm (Fin k)) : Equiv.Perm (Block k t) :=
  p.sumCongr (Equiv.refl (Fin t))

private def rawPerm {k t : ℕ} (p : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k + t)) :=
  finSumFinEquiv.symm.trans ((blockPerm (t := t) p).trans finSumFinEquiv)

private theorem blockId_reindex {k t : ℕ} (p : Equiv.Perm (Fin k))
    (tag : Fin k → Bool) (bin : Fin k → Fin t) (a : Fin k) :
    blockPerm p (blockId (reindex p (Equiv.refl _) tag) (reindex p (Equiv.refl _) bin) a) =
      blockId tag bin (p a) := by
  cases h : tag (p a) <;> simp [blockId, blockPerm, reindex, h]

private theorem mergedRaw_reindex {k t : ℕ} (p : Equiv.Perm (Fin k))
    (tag : Fin k → Bool) (bin : Fin k → Fin t) (fine : FineDraw k t)
    (coarse : Equiv.Perm (Fin (k + t))) :
    mergedRaw (blockId (reindex p (Equiv.refl _) tag) (reindex p (Equiv.refl _) bin))
        (reindex (blockPerm p) (permPrecomp p) fine) (permPrecomp (rawPerm p) coarse) =
      p.trans (mergedRaw (blockId tag bin) fine coarse) := by
  let original := blockId tag bin
  let moved := blockId (reindex p (Equiv.refl _) tag) (reindex p (Equiv.refl _) bin)
  have hblock (a : Fin k) : blockPerm p (moved a) = original (p a) :=
    blockId_reindex p tag bin a
  have hcoarse (a : Fin k) :
      permPrecomp (rawPerm p) coarse (finSumFinEquiv (moved a)) =
        coarse (finSumFinEquiv (original (p a))) := by
    simp only [permPrecomp, Equiv.coe_fn_mk, Equiv.trans_apply, rawPerm, Equiv.symm_apply_apply,
      hblock]
  have hfine (a : Fin k) :
      finePos moved (reindex (blockPerm p) (permPrecomp p) fine) a =
        finePos original fine (p a) := by
    simp only [finePos, reindex, Equiv.coe_fn_mk, permPrecomp, Equiv.trans_apply, hblock]
  have heq (a b : Fin k) : moved a = moved b ↔ original (p a) = original (p b) := by
    rw [← hblock, ← hblock, Equiv.apply_eq_iff_eq]
  apply perm_ext_of_compare
  intro a b
  change mergedRaw moved _ _ a < mergedRaw moved _ _ b ↔
    mergedRaw original fine coarse (p a) < mergedRaw original fine coarse (p b)
  simp only [mergedRaw_lt_iff, hcoarse, hfine, heq]

private theorem uniform_mean_reindex {A : Type} [Fintype A] [Nonempty A]
    (e : Equiv.Perm A) (f : A → ℝ) :
    (uniform : FiniteLaw A).mean (fun x => f (e x)) = uniform.mean f := by
  simpa only [uniform_mean, flatMean] using flatMean_equiv e f

private theorem product_uniform_mean_reindex {I A : Type} [Fintype I] [DecidableEq I]
    [Fintype A] [Nonempty A] (p : Equiv.Perm I) (e : Equiv.Perm A) (f : (I → A) → ℝ) :
    (product (fun _ : I => (uniform : FiniteLaw A))).mean (fun x => f (reindex p e x)) =
      (product (fun _ : I => (uniform : FiniteLaw A))).mean f := by
  unfold mean
  apply Fintype.sum_equiv (reindex p e)
  intro x
  rfl

/-- The merged order is uniform when tags, bins, fine permutations, and the
coarse permutation are sampled independently and uniformly. -/
theorem mean_merged_uniform {k t : ℕ} (ht : 0 < t) (f : Equiv.Perm (Fin k) → ℝ) :
    letI : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
    (product (fun _ : Fin k => (uniform : FiniteLaw Bool))).mean
      (fun tag => (product (fun _ : Fin k => (uniform : FiniteLaw (Fin t)))).mean
        (fun bin => (product (fun _ : Block k t => (uniform : FiniteLaw (Equiv.Perm (Fin k))))).mean
          (fun fine => (uniform : FiniteLaw (Equiv.Perm (Fin k))).mean
            (fun coarse => f (merged (blockId tag bin) fine coarse))))) =
      (uniform : FiniteLaw (Equiv.Perm (Fin k))).mean f := by
  letI : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  let tagLaw := product (fun _ : Fin k => (uniform : FiniteLaw Bool))
  let binLaw := product (fun _ : Fin k => (uniform : FiniteLaw (Fin t)))
  let fineLaw := product (fun _ : Block k t => (uniform : FiniteLaw (Equiv.Perm (Fin k))))
  let coarseLaw : FiniteLaw (Equiv.Perm (Fin (k + t))) := uniform
  let permLaw : FiniteLaw (Equiv.Perm (Fin k)) := uniform
  let avg (g : Equiv.Perm (Fin k) → ℝ) :=
    tagLaw.mean fun tag => binLaw.mean fun bin => fineLaw.mean fun fine =>
      coarseLaw.mean fun coarse => g (mergedRaw (blockId tag bin) fine coarse)
  have hraw :
      tagLaw.mean (fun tag => binLaw.mean (fun bin => fineLaw.mean (fun fine =>
        permLaw.mean (fun coarse => f (merged (blockId tag bin) fine coarse))))) = avg f := by
    apply tagLaw.mean_congr
    intro tag _
    apply binLaw.mean_congr
    intro bin _
    apply fineLaw.mean_congr
    intro fine _
    simpa only [permLaw, coarseLaw, uniform_mean, flatMean] using
      flatMean_merged_eq_raw (blockId tag bin) fine f
  have hInvariant (p : Equiv.Perm (Fin k)) : avg (fun q => f (p.trans q)) = avg f := by
    let stat (tag : Fin k → Bool) (bin : Fin k → Fin t) (fine : FineDraw k t)
        (coarse : Equiv.Perm (Fin (k + t))) := f (mergedRaw (blockId tag bin) fine coarse)
    have hchange :
        avg (fun q => f (p.trans q)) =
          tagLaw.mean (fun tag => binLaw.mean (fun bin => fineLaw.mean (fun fine =>
            coarseLaw.mean (fun coarse =>
              stat (reindex p (Equiv.refl _) tag) (reindex p (Equiv.refl _) bin)
                (reindex (blockPerm p) (permPrecomp p) fine) (permPrecomp (rawPerm p) coarse))))) := by
      simp only [avg, stat, mergedRaw_reindex]
    rw [hchange]
    rw [show tagLaw.mean (fun tag => binLaw.mean (fun bin => fineLaw.mean
        (fun fine => coarseLaw.mean (fun coarse =>
          stat (reindex p (Equiv.refl _) tag) (reindex p (Equiv.refl _) bin)
            (reindex (blockPerm p) (permPrecomp p) fine) (permPrecomp (rawPerm p) coarse))))) =
        tagLaw.mean (fun tag => binLaw.mean (fun bin => fineLaw.mean
        (fun fine => coarseLaw.mean (fun coarse =>
          stat tag (reindex p (Equiv.refl _) bin) (reindex (blockPerm p) (permPrecomp p) fine)
            (permPrecomp (rawPerm p) coarse))))) from
      product_uniform_mean_reindex p (Equiv.refl Bool) (fun tag => binLaw.mean (fun bin =>
        fineLaw.mean (fun fine => coarseLaw.mean (fun coarse =>
          stat tag (reindex p (Equiv.refl _) bin) (reindex (blockPerm p) (permPrecomp p) fine)
            (permPrecomp (rawPerm p) coarse)))))]
    apply tagLaw.mean_congr
    intro tag _
    rw [show binLaw.mean (fun bin => fineLaw.mean (fun fine => coarseLaw.mean
        (fun coarse => stat tag (reindex p (Equiv.refl _) bin)
          (reindex (blockPerm p) (permPrecomp p) fine) (permPrecomp (rawPerm p) coarse)))) =
        binLaw.mean (fun bin => fineLaw.mean (fun fine => coarseLaw.mean
        (fun coarse => stat tag bin
          (reindex (blockPerm p) (permPrecomp p) fine) (permPrecomp (rawPerm p) coarse)))) from
      product_uniform_mean_reindex p (Equiv.refl (Fin t)) (fun bin => fineLaw.mean
        (fun fine => coarseLaw.mean (fun coarse => stat tag bin
          (reindex (blockPerm p) (permPrecomp p) fine) (permPrecomp (rawPerm p) coarse))))]
    apply binLaw.mean_congr
    intro bin _
    rw [show fineLaw.mean (fun fine => coarseLaw.mean
        (fun coarse => stat tag bin (reindex (blockPerm p) (permPrecomp p) fine)
          (permPrecomp (rawPerm p) coarse))) =
        fineLaw.mean (fun fine => coarseLaw.mean
        (fun coarse => stat tag bin fine (permPrecomp (rawPerm p) coarse))) from
      product_uniform_mean_reindex (blockPerm p) (permPrecomp p) (fun fine => coarseLaw.mean
        (fun coarse => stat tag bin fine (permPrecomp (rawPerm p) coarse)))]
    apply fineLaw.mean_congr
    intro fine _
    exact uniform_mean_reindex (permPrecomp (rawPerm p)) (stat tag bin fine)
  change tagLaw.mean (fun tag => binLaw.mean (fun bin => fineLaw.mean (fun fine =>
    permLaw.mean (fun coarse => f (merged (blockId tag bin) fine coarse))))) = permLaw.mean f
  rw [hraw]
  calc
    avg f = permLaw.mean (fun p => avg (fun q => f (p.trans q))) := by
      simp only [hInvariant, mean_const]
    _ = avg (fun q => permLaw.mean (fun p => f (p.trans q))) := by
      simp only [avg]
      rw [mean_comm permLaw tagLaw]
      simp_rw [mean_comm permLaw binLaw, mean_comm permLaw fineLaw, mean_comm permLaw coarseLaw]
    _ = _ := by
      simp only [avg]
      have havg (q : Equiv.Perm (Fin k)) :
          permLaw.mean (fun p => f (p.trans q)) = permLaw.mean f :=
        uniform_mean_reindex (permPostcomp q) f
      simp only [havg, mean_const]

end QuasiKernelBounds.SamplerUniform
