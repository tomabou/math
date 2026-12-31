import Rank2.Internal.BagPrime

/-! Unweighted rectangular cuts and their elementary implementation. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Bag
open Set Cut
open scoped Classical

variable {V : Type} {E : V → V → Prop} {x y r i j : V} {S T : Set V}

def indicator (E : V → V → Prop) (i j : V) : ℕ := if E i j then 1 else 0

theorem indicate (E : V → V → Prop) (i j x y : V) :
    indicator E x y = indicator E x j * indicator E i j * indicator E i y ↔
    (E x y ↔ E x j ∧ E i j ∧ E i y) := by
  by_cases a : E x y <;> by_cases b : E x j <;> by_cases c : E i j <;>
    by_cases d : E i y <;> simp [indicator,a,b,c,d]

def web (g : Graph E) : Web V ℕ where
  edge := E
  symm := fun h => g.symm h
  irref := g.irref
  link := indicator E
  back := indicator E
  left := fun {i j} h => by simp [indicator,h]
  right := fun {i j} h => by simp [indicator,h]
  flip := by
    intro i j u w he e
    rw [indicate] at e ⊢
    rw [g.swap w u,g.swap w i,g.swap j i,g.swap j u,e]
    tauto
  rectangle := by
    intro i j u w he e
    rw [indicate] at e
    simpa [he] using e

theorem side_web (g : Graph E) (S : Set V) : (web g).Split S ↔ Side E S := by
  constructor
  · intro h i hi j hj e x hx y hy
    exact ((h i hi j hj e x hx y hy).edges e)
  · intro h i hi j hj e x hx y hy
    apply (indicate E i j x y).mpr
    rw [h i hi j hj e x hx y hy,and_iff_right (show E i j from e)]

theorem graph_linked (g : Graph E) : Linked (web g) univ := by
  intro S _ hs he
  obtain ⟨i,hi,j,hj,e⟩ := g.meet S hs (by obtain ⟨u,-,hu⟩ := he; exact ⟨u,hu⟩)
  exact ⟨i,hi,j,⟨trivial,hj⟩,e⟩

theorem graph_of_linked {A : Type} [Monoid A] {G : Web V A} (h : Linked G univ) :
    Graph G.edge := by
  refine ⟨fun _ _ => ⟨G.symm,G.symm⟩,G.irref,?_⟩
  intro S hs ht
  obtain ⟨y,hy⟩ := ht
  obtain ⟨i,hi,j,hj,e⟩ := h S (subset_univ _) hs ⟨y,trivial,hy⟩
  exact ⟨i,hi,j,hj.2,e⟩

section Machine
variable {m : ℕ} {K : Type} [Field K] [DecidableEq K] {D : Fin m → Fin m → Prop}
open Frag

def matrix (D : Fin m → Fin m → Prop) (i : Fin m) := included {j | D i j}

theorem matrix_eq (g : Graph D) : matrix D = adj (web g) := rfl

abbrev Probe (m : ℕ) := Both (Edges m) (Quad m)

def touch (i j : SelectV (Probe m) m) : Code (Probe m) Flag :=
  .read (.read .fst i) j

def probe (m : ℕ) : Query (Edges m) m :=
  let a : Code (Probe m) (PairV m) := .seq .snd .fst
  let b : Code (Probe m) (PairV m) := .seq .snd .snd
  let i := a.seq .fst
  let j := a.seq .snd
  let x := b.seq .fst
  let y := b.seq .snd
  let t := touch x y
  let r := both (touch x j) (both (touch i j) (touch i y))
  either (both t r) (both (opposite t) (opposite r))

theorem probe_valid (g : Gauge K) (q : Graph D) :
    Valid g (probe m) (matrix D) (web q) 34 0 := by
  have hl : Low g 0 (Edges m) (matrix D) := fun _ _ => trivial
  refine ⟨hl,?_⟩
  intro i j x y
  let z : Probe m K := (matrix D,(i,j),x,y)
  have h := Peek.snd (A := Edges m) (B := Quad m) g (matrix D) ((i,j),x,y)
  have t (a b : SelectV (Probe m) m) (v w : Fin m)
      (ha : Cost g a z v 0 0) (hb : Cost g b z w 0 0) :
      Tests g (touch a b) z (D v w) 2 0 :=
    Tests.make (((Cost.fst (D := Quad m) hl ((i,j),x,y)).read ha).read hb)
      (mem_included {j | D v j} w)
  have hi := h.left.left.cost (h := 0) trivial
  have hj := h.left.right.cost (h := 0) trivial
  have hx := h.right.left.cost (h := 0) trivial
  have hy := h.right.right.cost (h := 0) trivial
  have u := t _ _ _ _ hx hy
  have v := (t _ _ _ _ hx hj).both ((t _ _ _ _ hi hj).both (t _ _ _ _ hi hy))
  apply (((u.both v).either (u.opposite.both v.opposite)).iff ?_)
  rw [Web.Fits,web]
  simp only [indicate]
  tauto

end Machine
end Rank2.Internal.Bag
