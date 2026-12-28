import GMP.Queries.Bridge.Close

/-!
# Accounting for opening scans

A child opening may scan the entire present child input. Pay for
the marked occurrences from the graph's vertex bound. Pay for the
remaining rows from the per-row reserve built up as they arrived.
Thus an opening never charges the full parent slot capacity.
-/

namespace GMP.Queries.Bridge

open GMP.Cost GMP.Structures GMP.Structures.Mutations Keys.Index Net
open Keys (Bit)

variable {A B Y S T : Type} {d k u c base : ℕ} {C : Config}
  {V : Multiset (Edge A B)} {x : Multiset (Row A)}
  {t : Test d A B Y} {rate : ℕ → ℕ} {s : Data d A B S}
  {R : Account (Row A) S} {Q : Account (Row A) T}

def through (f : S → Run T) (z : Data d A B S) : Run (Data d A B T) :=
  let a := frame f ((z.1,z.2.1),z.2.2)
  ((a.1.1.1,a.1.1.2,a.1.2),a.2)

theorem through_checked {f : S → Run T} (h : Checked Bit f) :
    Checked Bit (through (d := d) (A := A) (B := B) f) := by certify_cost

theorem Live.through {f : S → Run T}
    (a : Live C d t V (u+c) R s x k) (l : Legal C.M x)
    (w : Works (viewTest t) rate) (pos : 0 < C.F) (ok : C.Good V)
    (child : ∀ p j, R s.2.2 p j → Legal (C.capacity d) p →
      (∀ r ∈ p.map Prod.snd, r ∈ x.map Prod.snd) →
        ∃ i, Q (f s.2.2).1 p i ∧ (f s.2.2).2+i ≤ base+p.card*c+j) :
    let e := Bridge.through f s
    ∃ i, Live C d t V u Q e.1 x i ∧ e.2+i ≤ base+C.limit d*c+k := by
  obtain ⟨v,b,j,sub,rfl,h,rfl⟩ := a
  obtain ⟨P,vis,link⟩ := h.expose
  have e := vis.child w pos (ok.shrink sub) (input_source l)
  obtain ⟨i,next,time⟩ := child _ _ link e.1 e.2.2
  refine ⟨i+b.card*u,⟨v,b,i,sub,rfl,vis.attach next,rfl⟩,?_⟩
  have size := Nat.mul_le_mul_right c e.2.1
  rw [Nat.add_mul] at size
  change (f s.2.2).2 + (i+b.card*u) ≤ _
  rw [Nat.mul_add b.card]
  omega

theorem Live.map {Q : Account (Row A) S} (a : Live C d t V u R s x k)
    (h : ∀ p j, R s.2.2 p j → Q s.2.2 p j) : Live C d t V u Q s x k := by
  obtain ⟨v,b,j,sub,rfl,r,rfl⟩ := a
  obtain ⟨_,vis,link⟩ := r.expose
  exact ⟨_,_,_,sub,rfl,vis.attach (R' := Q) (h _ _ link),rfl⟩

end GMP.Queries.Bridge
