import BDCancel

/-!
# A finite list of possible new equations

For a fixed history of rules and one polynomial test, form a finite list
independent of the field and of either array. If the test changes from zero
to nonzero while the old rules remain valid, one of the candidates holds
on a tuple of the first array and avoids every previous leading monomial.
-/

set_option autoImplicit false
noncomputable section
namespace BoundedRank
open MvPolynomial MonomialOrder

variable {d n m : ℕ} {F : Type} [Field F]

def Meets (hist : List (Rule d)) (A : Data d n F) : Prop := ∀ r ∈ hist, r.Holds A

def Novel (hist : List (Rule d)) (r : Rule d) : Prop :=
  OI.Fresh (OI.Dominated Rule.lead) hist r

def Found (hist : List (Rule d)) (opts : Finset (Rule d)) (A : Data d n F) : Prop :=
  ∃ r ∈ opts, Novel hist r ∧ r.Somewhere A

lemma Meets.pullback {hist : List (Rule d)} {A : Data d m F}
    (h : Meets hist A) (f : Inc n m) : Meets hist (pull A f) :=
  fun r hr => (h r hr).pullback f

lemma Found.inflate {hist : List (Rule d)} {s t : Finset (Rule d)} {A : Data d m F}
    (h : Found hist s A) (e : s ⊆ t) : Found hist t A := by
  obtain ⟨r,hr,w⟩ := h
  exact ⟨r,e hr,w⟩

lemma Found.pushforward {hist : List (Rule d)} {s : Finset (Rule d)} {A : Data d m F}
    {f : Inc n m} (h : Found hist s (pull A f)) : Found hist s A := by
  obtain ⟨r,hr,w,hs⟩ := h
  exact ⟨r,hr,w,hs.pushforward⟩

def Offers (hist : List (Rule d)) (p : Poly d n) : Prop :=
  ∃ opts : Finset (Rule d), ∀ {K : Type} [Field K] (A B : Data d n K),
    Meets hist A → Meets hist B → onData A p = 0 → onData B p ≠ 0 → Found hist opts A

def OffersStar (hist : List (Rule d)) (p : Form d n) : Prop :=
  ∃ opts : Finset (Rule d), ∀ {K : Type} [Field K] (A B : Data d (n+1) K),
    Meets hist A → Meets hist B → starValue A p = 0 → starValue B p ≠ 0 → Found hist opts A

lemma offer_of_zero (hist : List (Rule d)) : OffersStar hist (0 : Form d n) :=
  ⟨∅, fun _ B _ _ _ nz => (nz (map_zero (starValue B))).elim⟩

theorem offer_star (hist : List (Rule d)) (smaller : ∀ q : Poly d n, Offers hist q)
    (p : Form d n) : OffersStar hist p := by
  classical
  have wf : WellFounded (fun a b : Form d n =>
      toLex (lex.degree a) < toLex (lex.degree b)) :=
    InvImage.wf (fun p => toLex (lex.degree p)) wellFounded_lt
  induction p using wf.induction with
  | h p ih =>
    have more (q : Form d n)
        (lt : q ≠ 0 → toLex (lex.degree q) < toLex (lex.degree p)) :
        OffersStar hist q := by
      by_cases e : q = 0
      · rw [e]
        exact offer_of_zero hist
      exact ih q (lt e)
    let r : Rule d := ⟨n,p⟩
    by_cases hr : Novel hist r
    · obtain ⟨s₁,h₁⟩ := smaller (lex.leadingCoeff p)
      obtain ⟨s₂,h₂⟩ := more (p - lex.leadingTerm p) (lower_of_erase p)
      refine ⟨insert r (s₁ ∪ s₂), ?_⟩
      intro K _ A B a b za nb
      let i := Fin.succOrderEmb n
      by_cases xa : onData (pull A i) (lex.leadingCoeff p) = 0
      · by_cases xb : onData (pull B i) (lex.leadingCoeff p) = 0
        · have ya : starValue A (lex.leadingTerm p) = 0 := by
            simp only [leadingTerm,starValue, eval₂Hom_monomial]
            exact mul_eq_zero_of_left xa _
          have yb : starValue B (lex.leadingTerm p) = 0 := by
            simp only [leadingTerm,starValue, eval₂Hom_monomial]
            exact mul_eq_zero_of_left xb _
          have t := h₂ A B a b (by rw [map_sub,za,ya,sub_zero])
            (by rwa [map_sub,yb,sub_zero])
          exact t.inflate (fun _ hx => Finset.mem_insert_of_mem (Finset.mem_union_right _ hx))
        · have t := h₁ _ _ (a.pullback i) (b.pullback i) xa xb
          exact t.pushforward.inflate
            (fun _ hx => Finset.mem_insert_of_mem (Finset.mem_union_left _ hx))
      · exact ⟨r,Finset.mem_insert_self ..,hr,
          OrderEmbedding.ofStrictMono _ (strictMono_id (α := Fin (n+1))),za,xa⟩
    · unfold Novel OI.Fresh OI.Dominated at hr
      push_neg at hr
      obtain ⟨g,hg,hd⟩ := hr
      obtain ⟨f,hf⟩ := divisor hd
      let q := cancelAt p (expand f g.form) (expandExps f (lex.degree g.form))
      obtain ⟨s,hs⟩ := more q (lower_of_cancel hf (expand_degree f g.form))
      refine ⟨s,?_⟩
      intro K _ A B a b za nb
      apply hs A B a b
      · dsimp only [q]
        rw [cancelAt_eval _ _ _ (a g hg),za,mul_zero]
      · dsimp only [q]
        rw [cancelAt_eval _ _ _ (b g hg)]
        exact mul_ne_zero ((b g hg) (incPlus f)).2 nb

theorem offer (hist : List (Rule d)) (p : Poly d n) : Offers hist p := by
  induction n with
  | zero =>
    refine ⟨∅,?_⟩
    intro K _ A B _ _ z nz
    exact (nz (Subsingleton.elim A B ▸ z)).elim
  | succ n ih =>
    obtain ⟨q,rfl⟩ := pack_surj p
    obtain ⟨s,hs⟩ := offer_star hist ih q
    refine ⟨s,?_⟩
    intro K _ A B a b za nb
    rw [onData_pack] at za nb
    exact hs A B a b za nb


end BoundedRank
