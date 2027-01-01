import FastLDMI.Blocking.Choice

/-!
The same sparse equation selector builds the live spanning forest
and chooses one live neighbour per dead vertex. Connectivity follows
by testing the indicator of a component. The list retains the original
edge payloads and satisfies the induced edge bound used by sparse scans.
-/

namespace FastLDMI.Blocking.Forest
open Sparse Finset

abbrev Branch (X W : Type) := (X × X) × W

variable {X W K : Type} [Field K]

def arcs (L : List (Branch X W)) (x y : X) :=
  ∃ e ∈ L, e.1 = (x,y) ∨ e.1 = (y,x)

theorem arcs_rev {L : List (Branch X W)} {x y : X} (h : arcs L x y) : arcs L y x := by
  obtain ⟨e,he,g⟩ := h
  exact ⟨e,he,g.symm⟩

def flag (K : Type) [Field K] (a : X → Bool) (x : X) : K := if a x then 1 else 0

def encode (K : Type) [Field K] (a : X → Bool) : Encode (Branch X W) X K :=
  fun e => some ((e.1.1,flag K a e.1.2),(e.1.2,flag K a e.1.1))

variable {L S : List (Branch X W)} {a : X → Bool} {x y : X} {z : X → K}

theorem edge_solution (h : Solves (form (encode K a)) L z) (e : arcs L x y) :
    flag K a y * z x = flag K a x * z y := by
  obtain ⟨⟨⟨u,v⟩,w⟩,he,r⟩ := e
  have g := sub_eq_zero.mp (show flag K a v * z u - flag K a u * z v = 0 from h _ he)
  simp only [Prod.mk.injEq] at r
  rcases r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact g
  exact g.symm

theorem edge_equations (h : ∀ x y, arcs L x y → flag K a y * z x = flag K a x * z y) :
    Solves (form (encode K a)) L z := by
  rintro ⟨⟨x,y⟩,w⟩ he
  exact sub_eq_zero.mpr (h _ _ ⟨_,he,.inl rfl⟩)

theorem choice_connect (h : Choice (form (encode K a)) L S) (e : arcs L x y)
    (hx : a x) (hy : a y) : Chain (fun i => a i) (arcs S) x y := by
  classical
  let C := Chain (fun i => a i) (arcs S) x
  let t : X → K := fun i => if C i then 1 else 0
  have sol : Solves (form (encode K a)) S t := by
    apply edge_equations
    intro i j ij
    have active (i) (hi : C i) : a i := hi.ends.2
    by_cases ei : C i
    · by_cases hj : a j = true
      · have ej : C j := Chain.join ei (.step (active i ei) hj ij)
        simp [t,flag,ei,ej,active i ei,hj]
      have ej : ¬C j := fun e => hj (active j e)
      simp [t,flag,ei,ej,hj]
    · by_cases ej : C j
      · have hi : a i ≠ true := fun u =>
          ei (Chain.join ej (.rev (.step u (active j ej) ij)))
        simp [t,flag,ei,ej,hi]
      simp [t,ei,ej]
  have g := edge_solution (h.full _ sol) e
  by_contra bad
  have good : C x := .here hx
  change ¬C y at bad
  simp [flag,t,hx,hy,good,bad] at g

theorem choice_dead [DecidableEq X] (h : Choice (form (encode K a)) L S) (e : arcs L x y)
    (hx : ¬a x = true) (hy : a y) : ∃ z, a z = true ∧ arcs S x z := by
  by_contra! none
  have sol : Solves (form (encode K a)) S (LDMI.basis x) := by
    apply edge_equations
    intro i j ij
    by_cases ei : i = x
    · subst i
      have bad : a j ≠ true := fun u => none j u ij
      simp [flag,LDMI.basis,bad,hx]
    by_cases ej : j = x
    · subst j
      have bad : a i ≠ true := fun u => none i u (arcs_rev ij)
      simp [flag,LDMI.basis,bad,hx]
    simp [LDMI.basis,ei,ej]
  have g := edge_solution (h.full _ sol) e
  simp [flag,LDMI.basis,hx,hy] at g

theorem choice_covers [DecidableEq X] (h : Choice (form (encode K a)) L S) :
    Covers (fun i => a i) (arcs S) (arcs L) where
  exact _ _ e := by
    obtain ⟨w,k,f⟩ := e
    exact ⟨w,h.sub.subset k,f⟩
  connected _ _ e := choice_connect h e
  dead _ _ e := choice_dead h e

def Induced (L : List (Branch X W)) :=
  ∀ (T : List (Branch X W)), T.Sublist L → ∀ s : Finset X,
    (∀ e ∈ T, e.1.1 ∈ s ∧ e.1.2 ∈ s) → T.length ≤ s.card

theorem choice_induced [DecidableEq X] (h : Choice (form (encode K a)) L S) : Induced S := by
  intro T sub s ok
  apply (h.free.sub sub).length (form_linear _) (s := s)
  intro e he u v eq
  obtain ⟨l,r⟩ := ok e he
  simp only [form,encode,eval,eq _ l,eq _ r]

variable [Fintype X] [DecidableEq X]

def thin (K : Type) [Field K] [DecidableEq K] (N : ℕ) (a : X → Bool)
    (L : List (Branch X W)) := (choose N (encode K a) L).2

theorem thin_correct (K : Type) [Field K] [DecidableEq K] {N : ℕ} (size : Fintype.card X ≤ N)
    (a : X → Bool) (L : List (Branch X W)) :
    let T := thin K N a L
    T.Sublist L ∧ Covers (fun i => a i) (arcs T) (arcs L) ∧ Induced T := by
  have c := choose_correct size (encode K a) L
  exact ⟨c.sub,choice_covers c,choice_induced c⟩

end FastLDMI.Blocking.Forest
