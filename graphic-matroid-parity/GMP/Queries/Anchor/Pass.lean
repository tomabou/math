import GMP.Queries.Anchor.Node

/-!
# Opening, closing or advancing a child

One endpoint of the estimate is the current size of the mark set.
The remaining rows pay with their existing bypass credits.
-/

namespace GMP.Queries.Anchor

open GMP.Cost GMP.Structures.Mutations Keys.Index Net
open Keys (Bit)

variable {A S T Y : Type} {a d k b u c base : ℕ} {E : Bridge.Config} {t : Test a d A Y}
  {R : Account (Row (Item A)) S} {Q : Account (Row (Item A)) T} {g : Guide A d}
  {s : Node a d A S} {x : Multiset (Row (Item A))} {rate : ℕ → ℕ}

def pass (f : S → Run T) : Node a d A S → Run (Node a d A T) :=
  frame (Bridge.through f)

theorem pass_checked {f : S → Run T} (hf : Checked Bit f) :
    Checked Bit (pass (a := a) (d := d) (A := A) f) := by
  certify_cost [Bridge.through_checked (d := a) (A := Item A) (B := Tuple (d+1)) hf]

theorem Active.pass {f : S → Run T} (h : Active E t g b (u+c) R s x k) (l : Legal E.M x)
    (w : Works (viewTest t) rate) (pos : 0 < E.F)
    (child : ∀ p j, R s.2.2.2 p j → Legal (E.capacity a) p →
      (∀ r ∈ p.map Prod.snd, r ∈ x.map Prod.snd) →
        ∃ i, Q (f s.2.2.2).1 p i ∧ (f s.2.2.2).2+i ≤ base+p.card*c+j) :
    let y := Anchor.pass f s
    ∃ i, Active E t g b u Q y.1 x i ∧ y.2+i ≤ base+E.limit a*c+k := by
  obtain ⟨e,f₀,r,V,j,m,ok,sub,cv,live,rfl⟩ := h
  obtain ⟨i,next,tm⟩ := live.through l w pos (m.fit.shrink sub) child
  exact ⟨_,⟨e,f₀,r,V,i,m,ok,sub,cv,next,rfl⟩,by simp only [Anchor.pass,frame]; omega⟩

theorem Active.child {Q : Account (Row (Item A)) S} (h : Active E t g b u R s x k)
    (v : ∀ p j, R s.2.2.2 p j → Q s.2.2.2 p j) :
    Active E t g b u Q s x k := by
  obtain ⟨e,f,r,V,j,m,ok,sub,cv,live,rfl⟩ := h
  exact ⟨e,f,r,V,j,m,ok,sub,cv,live.map v,rfl⟩

theorem Active.forget {D : Cuts} (h : Active E t g b u R s x k)
    (incl : ∀ c q, D c q → g.cuts c q) :
    Active E t {g with cuts := D} b u R s x k := by
  obtain ⟨e,f,r,V,j,m,ok,sub,cv,live,rfl⟩ := h
  exact ⟨e,f,r,V,j,m,ok,sub,fun i q hq => cv i q (incl i q hq),live,rfl⟩

end GMP.Queries.Anchor
