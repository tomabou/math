import BDArray

/-! # Increasing substitutions preserve the lexicographic bounds on a star -/
set_option autoImplicit false
noncomputable section
namespace BoundedRank
open MvPolynomial MonomialOrder

variable {d n m : ℕ} {F : Type*} [CommRing F]

def record (p : Exps d n) : OI.Star d where
  n := n
  diagonal a := p (toLex (.inl (toLex a)))
  incident i b := p (toLex (.inr (toLex (i,toLex (b.1,toLex b.2)))))

def expandExps (f : Inc n m) (p : Exps d n) : Exps d m :=
  Finsupp.embDomain (rayEmb f).toEmbedding p

theorem divisor {p : Exps d n} {q : Exps d m} (h : (record p).Divides (record q)) :
    ∃ f : Inc n m, expandExps f p ≤ q := by
  obtain ⟨h₁,f,hf,h₂⟩ := h
  let u : Inc n m := OrderEmbedding.ofStrictMono f hf
  refine ⟨u, ?_⟩
  intro x
  by_cases h : x ∈ Set.range (rayEmb (d := d) u).toEmbedding
  · obtain ⟨a,rfl⟩ := h
    rw [expandExps,Finsupp.embDomain_apply_self]
    obtain ⟨w,rfl⟩ := toLex.surjective a
    cases w with
    | inl a => exact h₁ (ofLex a)
    | inr a =>
      let b := ofLex (ofLex a).2
      exact h₂ (ofLex a).1 (b.1,ofLex b.2)
  · rw [expandExps,Finsupp.embDomain_notin_range _ _ _ h]
    exact Nat.zero_le _

lemma expand_mono (f : Inc n m) {p q : Exps d n}
    (h : toLex p ≤ toLex q) : toLex (expandExps f p) ≤ toLex (expandExps f q) := by
  rcases h.eq_or_lt with he|hl
  · rw [toLex.injective he]
  obtain ⟨i,hi,lt⟩ := Finsupp.Lex.lt_iff.mp hl
  let e := (rayEmb (d := d) f).toEmbedding
  apply le_of_lt
  apply Finsupp.Lex.lt_iff.mpr
  refine ⟨e i,?_,?_⟩
  · intro j hj
    by_cases h : j ∈ Set.range e
    · obtain ⟨a,rfl⟩ := h
      simp only [ofLex_toLex,expandExps,e,Finsupp.embDomain_apply_self]
      exact hi a ((rayEmb f).lt_iff_lt.mp hj)
    · exact (Finsupp.embDomain_notin_range _ p _ h).trans
        (Finsupp.embDomain_notin_range _ q _ h).symm
  · simp only [ofLex_toLex,expandExps,e,Finsupp.embDomain_apply_self]
    exact lt

def expand (f : Inc n m) (p : Form d n) : Form d m :=
  rename (rayEmb f).toEmbedding (MvPolynomial.map (reindex f) p)

lemma expand_at (f : Inc n m) (p : Form d n) (D : Data d (m+1) F) :
    starValue D (expand f p) = starValue (pull D (incPlus f)) p := by
  unfold expand starValue
  rw [eval₂Hom_rename]
  have e := eval₂_map (reindex (d := d) f) ((D ∘ edge) ∘ (rayEmb f).toEmbedding)
    (onData (pull D (Fin.succOrderEmb m))) p
  refine e.trans ?_
  congr 1
  · apply RingHom.ext
    intro a
    rw [RingHom.comp_apply,onData_reindex]
    rfl
  · funext x
    change D (edge (rayMap f x)) = D (push (incPlus f) (edge x))
    rw [edge_map]

lemma expand_coeff (f : Inc n m) (p : Form d n) (a : Exps d n) :
    coeff (expandExps f a) (expand f p) = reindex f (coeff a p) := by
  rw [expand,expandExps,coeff_rename_embDomain,coeff_map]

lemma expand_degree (f : Inc n m) (p : Form d n) :
    toLex (lex.degree (expand f p)) ≤ toLex (expandExps f (lex.degree p)) := by
  classical
  apply degree_le_iff (m := lex) |>.mpr
  intro q hq
  rw [expand,support_rename_of_injective (rayEmb f).toEmbedding.injective] at hq
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hq
  rw [← Finsupp.embDomain_eq_mapDomain]
  exact expand_mono f (le_degree (m := lex) (support_map_subset _ _ ha))

end BoundedRank
