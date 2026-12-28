import GMP.Panels.Code

/-!
# A position for every selected end

The assignments are derived from the input level lists, without a
separate bijection. If the selected minors are regular, no two assigned
positions coincide.
-/

namespace GMP.Panels.Code

open Matrix Sum Program

variable {X : Type} {k n : ℕ} {ds : List ℕ} (B : PhysicalBoard X k)

abbrev group (c : Code X n ds) (ps : List (Pick n ds)) := packet n ds (form B n ds c) ps

def lower (n : ℕ) : (ds : List ℕ) → (c : Code X n ds) → (ps : List (Pick n ds)) →
    (group B c ps).Index → X
  | [] => fun _ _ => Empty.elim
  | r::ds => fun c ps => Sum.elim
    (fun i => name r ds c.2 (Minor.row (ps.map firstBlock) i))
    (lower r ds c.2 (ps.map Prod.snd))

def upper (n : ℕ) : (ds : List ℕ) → (c : Code X n ds) → (ps : List (Pick n ds)) →
    (group B c ps).Index → X
  | [] => fun _ _ => Empty.elim
  | r::ds => fun c ps => Sum.elim
    (fun i => B.mate (c.1 (Minor.col (ps.map firstBlock) i)))
    (upper r ds c.2 (ps.map Prod.snd))

abbrev Ends (c : Code X n ds) (ps : List (Pick n ds)) :=
  (group B c ps).Index ⊕ (group B c ps).Index

def place (c : Code X n ds) (ps : List (Pick n ds)) : Ends B c ps → X :=
  Sum.elim (lower B n ds c ps) (upper B n ds c ps)

def pull (c : Code X n ds) (ps : List (Pick n ds)) : Matrix (Ends B c ps) (Ends B c ps) Bit :=
  B.contact.submatrix (place B c ps) (place B c ps)

variable {B} {c : Code X n ds} {ps : List (Pick n ds)}


theorem position (ok : Exact B.level n ds c) (i : (group B c ps).Index) :
    B.level (lower B n ds c ps i) = (group B c ps).grade i ∧
    B.level (upper B n ds c ps i) + (group B c ps).grade i = 2*k+1 ∧
    ∀ j, (group B c ps).grade i = (group B c ps).grade j →
      B.contact (lower B n ds c ps i) (upper B n ds c ps j) = (group B c ps).minor i j := by
  induction ds generalizing n with
  | nil => exact Empty.elim (show Empty from i)
  | cons r ds ih =>
    let T := group B c.2 (ps.map Prod.snd)
    have ht : T.depth = ds.length := packet_depth _ _ _ _
    change Minor.Sites (ps.map firstBlock) ⊕ T.Index at i
    have exact' : Exact B.level r ds c.2 := ok.2
    cases i with
    | inl i =>
      let u := Minor.row (ps.map firstBlock) i
      let v := Minor.col (ps.map firstBlock) i
      have hv : B.level (c.1 v) = ds.length + 1 := ok.1.1 v
      refine ⟨(exact'.top.1 u).trans ht.symm,?_,?_⟩
      · change B.level (B.mate (c.1 v)) + T.depth = 2*k+1
        have := B.gain (c.1 v) (by omega)
        omega
      · intro j eq
        change Minor.Sites (ps.map firstBlock) ⊕ T.Index at j
        cases j with
        | inl j => rfl
        | inr j => exact False.elim ((T.low j).ne' eq)
    | inr i =>
      obtain ⟨lo,hi,entry⟩ := ih (c := c.2) (ps := ps.map Prod.snd) exact' i
      refine ⟨lo,hi,?_⟩
      intro j eq
      change Minor.Sites (ps.map firstBlock) ⊕ T.Index at j
      cases j with
      | inl j => exact False.elim ((T.low i).ne eq)
      | inr j => exact entry j eq

def wiring (ok : Exact B.level n ds c) (h : ds.length = k+1) :
    (group B c ps).Wiring k (B.level ∘ place B c ps) (pull B c ps) where
  place := Equiv.refl _
  depth := (packet_depth _ _ _ _).trans h
  left i := (position ok i).1
  right i := (position ok i).2.1
  entry i := (position ok i).2.2


theorem regular_iff (ok : Exact B.level n ds c) (h : ds.length = k+1) :
    Cumulative n ds (form B n ds c) ps ↔
      (group B c ps).sources ∧ (pull B c ps).det ≠ 0 :=
  wired (wiring ok h) (fun _ _ ne => B.tight _ _ ne) (fun _ _ => B.skew _ _)

theorem placed_injective (ok : Exact B.level n ds c) (h : ds.length = k+1)
    (regular : Cumulative n ds (form B n ds c) ps) : Function.Injective (place B c ps) := by
  intro i j eq
  by_contra ne
  apply ((regular_iff ok h).mp regular).2
  apply Matrix.det_zero_of_row_eq ne
  funext u
  simp only [pull,submatrix_apply,eq]

end GMP.Panels.Code
