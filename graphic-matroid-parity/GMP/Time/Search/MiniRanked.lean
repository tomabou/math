import GMP.Time.Search.MiniModels

/-!
# Priority conditions on a fixed arrival prefix
-/

namespace GMP.Search.Mini

open GMP.Cost GMP.Queries.Digit

namespace Local

namespace System

def height (b : System) (i : ℕ) := level (b.z i)
def index (b : System) (i : ℕ) := key (b.z i)

structure Ranked (b : System) : Prop where
  higher : ∀ {i j x y}, b.edges i j → b.edges x y → b.index i ≤ b.index x →
    b.height i ≤ b.height x
  lower : ∀ {i j x y}, b.edges i j → b.edges x y → b.index j ≤ b.index y →
    b.height j ≤ b.height y
  high_unique : ∀ {i j x y}, b.edges i j → b.edges x y → b.index i = b.index x → i = x
  low_unique : ∀ {i j x y}, b.edges i j → b.edges x y → b.index j = b.index y → j = y

def priority (b : System) (x y : ℕ) := toLex (b.index x,b.index y)
def Present (b : System) (R : Rel) := ∀ i j, R i j → b.edges i j
def minimal (b : System) (R : Rel) (x y : ℕ) :=
  R x y ∧ ∀ i < b.k, ∀ j < b.k, R i j → b.priority x y ≤ b.priority i j

variable {b : System} {i j x y : ℕ} {R : Rel}

theorem highOrder (e : b.edges i j) (f : b.edges x y) :
    b.keys i x ↔ b.index i < b.index x :=
  ⟨fun p => p.2.2,fun p => ⟨(b.in_range e).1,(b.in_range f).1,p⟩⟩

theorem lowOrder (e : b.edges i j) (f : b.edges x y) :
    b.keys j y ↔ b.index j < b.index y :=
  ⟨fun p => p.2.2,fun p => ⟨(b.in_range e).2,(b.in_range f).2,p⟩⟩

theorem Ranked.minimal (g : b.Ranked) (p : b.Present R)
    (f : earliest b.k R b.keys b.keys x y) : b.minimal R x y := by
  have u := p _ _ f.1.1
  refine ⟨f.1.1,?_⟩
  intro i a j d w
  have v := p _ _ w
  apply Prod.Lex.toLex_le_toLex.mpr
  rcases lt_trichotomy (b.index x) (b.index i) with lt | eq | gt
  · exact .inl lt
  · have he := g.high_unique u v eq
    subst i
    exact .inr ⟨eq,le_of_not_gt (fun m => f.1.2 _ d w ((lowOrder v u).mpr m))⟩
  exact (f.2 _ a _ d w ((highOrder v u).mpr gt)).elim

theorem minimal.first (g : b.minimal R x y) (a : x < b.k) :
    earliest b.k R b.keys b.keys x y := by
  refine ⟨⟨g.1,?_⟩,?_⟩
  · intro j d h m
    exact (g.2 _ a _ d h).not_gt (Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl,m.2.2⟩))
  intro i p j d h m
  exact (g.2 _ p _ d h).not_gt (Prod.Lex.toLex_lt_toLex.mpr (.inl m.2.2))

end System

end Local

end GMP.Search.Mini

