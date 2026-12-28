import GMP.Queries.Bridge.Expose

/-!
# A mixed query on walks, representatives and direct arrivals

The cost of evaluating one actual row is explicit. The input to
the true test contains no historical row coordinate.
-/

namespace GMP.Queries.Bridge

open GMP.Cost GMP.Structures GMP.Structures.Mutations Keys.Index Net
open Keys (Bit)
open Digit.Dynamic (original expand)

variable {A B S Y Z X : Type} {d c k u : ℕ} {C : Config}
  {v V : Multiset (Edge A B)} {b x : Multiset (Row A)}
  {t : Test d A B Y} {R : Account (Row A) S}
  {rate : ℕ → ℕ} {s : Data d A B S}
  {P : Multiset (Row (A × B))} {r : A → Bit}
  {q : Reader Z A} {z : Z} {y : Y} {g : ℕ → A × B → Y → Bit}
  {pot : ℕ → Bit} {n : Network d (A × B)} {f : Pool.Data (Base A B)}

def lift (q : Reader Z A) : Reader Z (A × B) :=
  fun u => q (u.1,u.2.1)

def answer (d : ℕ) (t : Test d A B Y) (w : A × B) (q : Reader Z A) :
    Machine (Network d (A × B)) Z A Y :=
  fun u =>
    let a := Net.locate d t w (lift q) u
    ((a.1.1,a.1.2.1,a.1.2.2.1),a.2)

def raw (v : Multiset (Edge A B)) (r : A → Bit) (g : A × B → Bit) (pot : ℕ → Bit) :=
  Net.Raw v (fun z => r z.1) g pot

theorem lift_checked (u : Checked Bit q) : Checked Bit (lift (B := B) q) := by certify_cost

theorem answer_checked (a : Scalar Bit A) (e : Scalar Bit B) (w : Works (viewTest t) rate)
    (blank : A × B) (l : Checked Bit q) : Checked Bit (answer d t blank q) := by
  certify_cost [locate_checked (.pair a e) w (lift_checked (B := B) l) blank]

theorem Visible.answer (a : Visible C d t f n v P)
    (w : Works (viewTest t) rate) (pos : 0 < C.F) (ok : C.Good v)
    (cover : C.N ≤ C.F^d) (test : reports d t g)
    (matrix : raw v r (fun e => g C.h e y) pot)
    (reader : Tests q z r ((input v b).map Prod.snd) c)
    (blank : A × B) :
    let o := Bridge.answer d t blank q ((n,z),y)
    o.1.1 = (n,z) ∧ Reduces ((input v b).map Prod.snd) ((output P b).map Prod.snd)
      r o.1.2 ∧ o.2 ≤ rate C.h+3+2^d*(c+2) := by
  have read : Tests (lift q) z (fun e : A × B => r e.1) (expand original v) c :=
    fun e he => reader _ (input_mem.mpr (.inl ⟨e.2,he⟩))
  obtain ⟨_,_,rfl,_,_,act⟩ := a.2.locate (q := lift q) (c := c) (z := z) w pos ok cover test
  have e := act blank y _ pot matrix read
  refine ⟨e.1,⟨?_,?_⟩,e.2.2⟩
  · intro h
    obtain ⟨m,nz⟩ := e.2.1.sound h
    exact ⟨input_mem.mpr (.inl ⟨_,m⟩),nz⟩
  · intro miss h i hi
    rcases input_mem.mp hi with ⟨j,hj⟩|hb
    · apply e.2.1.complete miss _ (i,j) hj
      intro m hm
      exact h _ (output_mem.mpr (.inl ⟨m.2,hm⟩))
    · exact h _ (output_mem.mpr (.inr hb))

end GMP.Queries.Bridge
