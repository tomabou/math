import GMP.Panels.CutEvents

/-!
# A uniform account for processing old and new descendants
-/

namespace GMP.Panels.Cuts

open GMP.Cost Colors Dispatch

variable {S : Type} {n amount due cap : ℕ} {F : Forest} {q : Directory S} {C : Catalog q n}
  {p : Facts} {s t : Slots} {a b : Domain S} {u v : Mark n}
  {f : Map n} {h : Clock} {xs ys future past next : List ℕ} {z : Run (Stage S)}

def left (past future : List ℕ) := 90*past.length + 200*future.length

structure Recorded (C : Catalog q n) (F : Forest) (f : Map n) (p : Facts)
    (s : Slots) (a : Domain S) (u : Mark n) (xs past future : List ℕ)
    (z : Run (Stage S)) (cap : ℕ) : Prop where
  facts : z.1.1.1.1 = p ∧ z.1.1.2.1 = F.records
  external : Outside s z.1.1.2.2 p.1 p.2.1
  window : Calendar z.1.1.2.2 p.1 p.2.1 z.1.1.1.2 past future
  hidden : Tightened F a.1 z.1.2.1 p.2.2.1 xs
  charge : ∃ v, Effect C F f u v a z.1.2 ∧ z.2 + bank C v z.1.2 + left past future ≤ cap

theorem Recorded.idle (ok : Ready C F f u a) (cal : Calendar s p.1 p.2.1 h past future)
    (same : Tightened F a.1 a.1 p.2.2.1 xs)
    (amount : ℕ) :
    Recorded C F f p s a u xs past future (stage F p h s a,amount)
      (bank C u a + left past future + amount) :=
  ⟨⟨rfl,rfl⟩,.refl _ _ _,cal,same,u,ok.refl,by dsimp only [stage]; omega⟩

theorem Recorded.cost (h : Recorded C F f p s a u xs past future z due)
    (bound : amount + due ≤ cap) :
    Recorded C F f p s a u xs past future (z.1,amount+z.2) cap := by
  obtain ⟨v,ef,pay⟩ := h.charge
  exact ⟨h.facts,h.external,h.window,h.hidden,v,ef,by dsimp only; omega⟩

theorem Recorded.pad (h : Recorded C F f p s a u xs past future z due)
    (bound : due ≤ cap) :
    Recorded C F f p s a u xs past future z cap := by
  obtain ⟨v,ef,pay⟩ := h.charge
  exact ⟨h.facts,h.external,h.window,h.hidden,v,ef,pay.trans bound⟩

theorem Recorded.prepend {i : ℕ} (h : Recorded C F f p s b v xs past future z due)
    (eff : Effect C F f u v a b) (size : a.1.size = F.limit)
    (hidden : Hidden a.1 b.1 (F.node i).start (F.node i).stop)
    (off : ¬ Covers F i p.2.2.1)
    (bound : amount + due ≤ cap) :
    Recorded C F f p s a u (i::xs) past future (z.1,amount+z.2) cap := by
  obtain ⟨w,q,pay⟩ := h.charge
  exact ⟨h.facts,h.external,h.window,Tightened.cons hidden h.hidden size off,
    w,eff.trans q,by dsimp only; omega⟩

theorem Recorded.covering {i : ℕ} (h : Recorded C F f p t a u xs past future z due)
    (old : Outside s t p.1 p.2.1) (on : Covers F i p.2.2.1)
    (bound : amount + due ≤ cap) :
    Recorded C F f p s a u (i::xs) past future (z.1,amount+z.2) cap := by
  obtain ⟨v,ef,pay⟩ := h.charge
  exact ⟨h.facts,old.trans h.external,h.window,h.hidden.only on,v,ef,by dsimp only; omega⟩

end GMP.Panels.Cuts
