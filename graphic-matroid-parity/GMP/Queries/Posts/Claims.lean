import GMP.Queries.Posts.Cross

/-!
# Reducing directory correctness to incidences of individual records

Cover is one-sided, allowing a hit on just one auxiliary path of
a four-ended row. A positive answer includes a proof about the
two scalar entries and any additional geometric information.
-/

namespace GMP.Queries.Posts

open GMP.Cost GMP.Panels GMP.Panels.Dispatch Classes
open GMP.Structures.Mutations

variable {R Y : Type} {f : System R Y} {n : ℕ} {π : Plan f n}
  {x : Date π} {u : Front (Fin n)} {s : State f} {y : Y}
  {a : ArrayOf R} {φ : Equiv.Perm (Fin n)} {k : ℕ}

abbrev Claim (n : ℕ) := Fin n → Short.Crossing → Prop

variable {p : Decode R Y} {q : Request} {v : Fin n → Bit} {P : Claim n}
  {g : Marks R} {w : Short.Crossing}

def Selects (t : Table R) (q : Request) (g : Marks R) (i : Fin n) (r : R) :=
  ∃ b, HoldsRow t (block q b) i r ∧ g b r ≠ 0

structure Test (x : Date π) (u : Front (Fin n)) (y : Y) (a : ArrayOf R)
    (p : Decode R Y) (q : Request) (v : Fin n → Bit) (P : Claim n) (g : Marks R) : Prop where
  issued : Requests x u y a q g
  cover : ∀ i, Permitted u q.2.2 i → v i ≠ 0 → ∃ r, Selects (table π.r a) q g i r
  report : ∀ i, Permitted u q.2.2 i → ∀ r, Selects (table π.r a) q g i r →
    ∃ c d, Reads p y (q,r) d c ∧ d.1 = i.val ∧
      P i (emit d (u.tint i).val) ∧ π.hunt+c+8 ≤ π.price

def Result (u : Front (Fin n)) (q : Request) (v : Fin n → Bit) (P : Claim n)
    (w : Short.Crossing) : Prop :=
  (w = absent ∧ ∀ i, Permitted u q.2.2 i → v i = 0) ∨
  ∃ i, Permitted u q.2.2 i ∧ P i w

def Ready (x : Date π) (u : Front (Fin n)) (p : Decode R Y) (q : Request)
    (v : Fin n → Bit) (P : Claim n) :=
  π.hunt + 2 ≤ π.price ∧
  ∀ y a, x.config y → x.labels a → ∃ g, Test x u y a p q v P g

def Delivered (s : State f) (z : Run (State f × Short.Crossing)) (c : ℕ)
    (pred : Short.Crossing → Prop) :=
  z.1.1 = s ∧ z.2 ≤ c ∧ pred z.1.2

theorem Holds.cross (h : Holds x u s y a φ k) (b : π.hunt + 2 ≤ π.price)
    (e : Test x u y a p q v P g) :
    Delivered s (Posts.cross f π.r p (s,q)) π.price (Result u q v P) := by
  obtain ⟨same,hit,paid⟩ := h.hunt e.issued
  let r := (Posts.hunt f π.r (s,q)).1.2
  change Located _ r at hit
  unfold Delivered
  simp only [Posts.cross,Cost.bind,frame,inspect,branch,ret,same]
  split
  · next found =>
    obtain ⟨i,ok,l⟩ := hit.sound found
    obtain ⟨c,d,read,slot,correct,bill⟩ := e.report i ok r.2 l
    obtain ⟨res,cost⟩ := h.decode read slot
    change (showRow f p (s,q,r.2)).1.1 = s ∧ _ ∧
      Result u q v P (showRow f p (s,q,r.2)).1.2
    rw [res]
    unfold r at cost
    exact ⟨rfl,by omega,.inr ⟨i,ok,correct⟩⟩
  · next miss =>
    refine ⟨rfl,by omega,.inl ⟨rfl,?_⟩⟩
    intro i ok
    by_contra nz
    obtain ⟨m,sel⟩ := e.cover i ok nz
    exact miss (hit.complete _ ⟨i,ok,sel⟩)

theorem Ready.run (e : Ready x u p q v P) (h : Good x u s) :
    Delivered s (cross f π.r p (s,q)) π.price (Result u q v P) := by
  obtain ⟨_,_,_,r⟩ := h.unpack
  obtain ⟨_,t⟩ := e.2 _ _ r.env r.table
  exact r.cross e.1 t

end GMP.Queries.Posts
