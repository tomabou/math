import GMP.Time.Search.WalkCode
import GMP.Cluster.Holes

/-!
# The four fixed marks of a path terminal

A mark is an incident tree edge at an endpoint. All marks are kept,
including repetitions. Every marked path is followed through the
grouped hierarchy. A node reached on several paths is handled once.
-/

namespace GMP.Search.Geometry

open GMP.Cost GMP.Shell GMP.Cluster GMP.Queries.Digit

abbrev Four := ℕ × ℕ × ℕ × ℕ

def tuples (x : Four) : Cluster.Names 4 := (x.1,x.2.1,x.2.2.1,x.2.2.2,())

def listed (x : Four) (e : ℕ) :=
  e = x.1 ∨ e = x.2.1 ∨ e = x.2.2.1 ∨ e = x.2.2.2

def mapFour (f : ℕ → ℕ) (x : Four) : Four :=
  (f x.1,f x.2.1,f x.2.2.1,f x.2.2.2)

def marks (s : Store) (p : Ink) : Four :=
  ((mark s p.1.1).1,(mark s p.1.2).1,(mark s p.2.1).1,(mark s p.2.2).1)

def marksRead (z : Store × Ink) : Run Four :=
  Cost.bind (mark z.1 z.2.1.1) fun a =>
  Cost.bind (mark z.1 z.2.1.2) fun b =>
  Cost.bind (mark z.1 z.2.2.1) fun c =>
  Cost.bind (mark z.1 z.2.2.2) fun d =>
  ret (a,b,c,d)

theorem marksRead_checked : Expr Bit marksRead := by certify_cost [exprMark (F := Bit)]

theorem marksRead_eq (s : Store) (p : Ink) : marksRead (s,p) = (marks s p,12) := rfl

theorem names_four (x : Four) (e : ℕ) : e ∈ Tuple.names 4 (tuples x) ↔ listed x e := by
  simp [tuples,Tuple.names,listed]

theorem listed_map (x : Four) (f : ℕ → ℕ) (a : ℕ) :
    listed (mapFour f x) a ↔ ∃ e, listed x e ∧ a = f e := by
  simp only [listed,mapFour]
  constructor
  · rintro (h|h|h|h)
    · exact ⟨_,.inl rfl,h⟩
    · exact ⟨_,.inr (.inl rfl),h⟩
    · exact ⟨_,.inr (.inr (.inl rfl)),h⟩
    exact ⟨_,.inr (.inr (.inr rfl)),h⟩
  rintro ⟨e,rfl|rfl|rfl|rfl,rfl⟩ <;> simp

variable {s : Store} {p : Ink} {N e : ℕ} {R : Region}

theorem mark_valid (g : Incidence s N) (h : validInk N p) (mem : listed (marks s p) e) :
    Valid N e := by
  rcases mem with rfl|rfl|rfl|rfl
  · exact g.start _ h.1
  · exact g.start _ h.2.1
  · exact g.start _ h.2.2.1
  exact g.start _ h.2.2.2

theorem unmarked (g : Incidence s N) (h : validInk N p)
    (out : ∀ e, listed (marks s p) e → ¬ R e) :
    Unmarked s N R (wash s p) :=
  (g.unmarked_path h.1 h.2.1 (out _ (.inl rfl)) (out _ (.inr (.inl rfl)))).add
    (g.unmarked_path h.2.2.1 h.2.2.2 (out _ (.inr (.inr (.inl rfl))))
      (out _ (.inr (.inr (.inr rfl)))))

end GMP.Search.Geometry
