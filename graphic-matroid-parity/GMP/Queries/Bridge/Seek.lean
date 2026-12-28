import GMP.Queries.Bridge.Find

/-!
# Querying a whole layer

The child is called only if the closed walks do not already yield
a genuine witness. All directory and query-state arrays are restored.
-/

namespace GMP.Queries.Bridge

open GMP.Cost GMP.Structures GMP.Structures.Mutations Keys.Index Net
open Keys (Bit)

variable {A B S Y Z X : Type} {d c k u j : ℕ} {C : Config}
  {v V : Multiset (Edge A B)} {b x : Multiset (Row A)}
  {t : Test d A B Y} {R : Account (Row A) S}
  {rate : ℕ → ℕ} {s : Data d A B S}
  {r : A → Bit} {q : Reader Z A} {z : Z} {y : Y} {g : ℕ → A × B → Y → Bit}
  {pot : ℕ → Bit} {query : Machine S Z A X} {i : X}

def seek (d : ℕ) (t : Test d A B Y) (w : A × B) (q : Reader Z A) (child : Machine S Z A X) :
    Machine (Data d A B S) Z A (Y × X) :=
  fun p =>
    let a := frame (Marks.serve (answer d t w q) child)
      (p.1.1.1,(p.1.1.2,p.1.2),p.2)
    ((((a.1.1,a.1.2.1.1),a.1.2.1.2),a.1.2.2),a.2)

theorem seek_checked (a : Scalar Bit A) (e : Scalar Bit B) (w : Works (viewTest t) rate)
    (blank : A × B) (l : Checked Bit q) (child : Checked Bit query) :
    Checked Bit (seek d t blank q query) := by
  certify_cost [Marks.serve_checked a (answer_checked a e w blank l) child]

def Hit (x : Multiset (Row A)) (r : A → Bit) (u : Maybe A) :=
  Located (fun m => m ∈ x.map Prod.snd ∧ r m ≠ 0) u

def Solves (query : Machine S Z A X) (s : S) (z : Z) (i : X)
    (x : Multiset (Row A)) (r : A → Bit) (c : ℕ) :=
  let t := query ((s,z),i)
  t.1.1 = (s,z) ∧ Hit x r t.1.2 ∧ t.2 ≤ c

def queryCost (d rate c j : ℕ) := rate+3+2^d*(c+2)+j+2

theorem Live.seek (a : Live C d t V u R s x k) (l : Legal C.M x)
    (w : Works (viewTest t) rate) (pos : 0 < C.F) (ok : C.Good V)
    (cover : C.N ≤ C.F^d) (test : reports d t g)
    (matrix : ∀ v ≤ V, ∀ b, x = input v b → raw v r (fun e => g C.h e y) pot)
    (reader : Tests q z r (x.map Prod.snd) c)
    (child : ∀ p k, R s.2.2 p k → Legal (C.capacity d) p →
      (∀ a ∈ p.map Prod.snd, a ∈ x.map Prod.snd) → Solves query s.2.2 z i p r j)
    (blank : A × B) :
    Solves (Bridge.seek d t blank q query) s z (y,i) x r (queryCost d (rate C.h) c j) := by
  obtain ⟨v,b,j,sub,rfl,h,_⟩ := a
  obtain ⟨P,visible,ready⟩ := h.expose
  have good := ok.shrink sub
  have facts := visible.child w pos good (input_source l)
  have act := visible.answer w pos good cover test (matrix v sub b rfl) reader blank
  have tail := child _ _ ready facts.1 facts.2.2
  have full := Marks.serve_spec act.1 act.2.1 act.2.2 tail.1 tail.2.1 tail.2.2 facts.2.2
  refine ⟨?_,full.2⟩
  simp only [Bridge.seek,frame,full.1]

end GMP.Queries.Bridge
