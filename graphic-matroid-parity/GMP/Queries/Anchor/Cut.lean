import GMP.Queries.Anchor.Node

/-!
# One charged threshold on an open layer
-/

namespace GMP.Queries.Anchor

open GMP.Cost GMP.Structures.Mutations Keys.Index Net
open Keys (Bit)

abbrev Threshold := ℕ × ℕ

variable {A S Y : Type} {a d k b u c : ℕ} {E : Bridge.Config} {t : Test a d A Y}
  {R : Account (Row (Item A)) S} {g : Guide A d}
  {s : Node a d A S} {x : Multiset (Row (Item A))} {p : Handler (Row (Item A)) S}
  {rate : ℕ → ℕ}

def zone (s : Scale × Threshold) : Run Ordered.Request :=
  Cost.bind (Cost.mul s.2.1 s.1.1) fun l =>
  Cost.bind (Cost.add s.2.1 1) fun i =>
  Cost.bind (Cost.mul i s.1.1) fun h =>
  Cost.bind (Cost.add l s.2.2) fun j =>
  ret (l,h,s.1.2.1,j)

def cut (z : A) (a d : ℕ) (t : Test a d A Y) (p : Handler (Row (Item A)) S)
    (s : Node a d A S × Threshold) : Run (Node a d A S) :=
  Cost.bind (zone (s.1.1.1,s.2)) fun j =>
  let r := frame (Bridge.trim (Bridge.evacuate a t (defaultRow z d) p))
    ((s.1.1.1,s.1.1.2.2),(s.1.1.2.1,j),s.1.2)
  (((r.1.1.1,r.1.2.1.1,r.1.1.2),r.1.2.2),r.2)

theorem cut_checked (sc : Scalar Bit A) (w : Works (viewTest t) rate)
    (z : A) (hp : Checked Bit p) : Checked Bit (cut z a d t p) := by
  certify_cost [Bridge.trim_checked
    (Bridge.evacuate_checked (.pair .index sc) (tuple (d+1)) w (defaultRow z d) hp)]

def cutPrice (h : ℕ) := Ordered.priceInspect h+11

theorem Active.cut (h : Active E t g b u R s x k) (l : Legal E.M x)
    (w : Works (viewTest t) rate) (pos : 0 < E.F) (z : A)
    (ch : Funded p (Legal (E.capacity a)) R c)
    (max : Bridge.debit a (rate E.h) c u+9 ≤ b)
    {i : ℕ} {v : Fuel} (use : Spends g.fuel v g.C i) (q : ℕ) :
    let y := Anchor.cut z a d t p (s,i,q)
    ∃ j, Active E t (g.insert i q v) b u R y.1 x j ∧ y.2+j ≤ cutPrice E.h+k := by
  obtain ⟨e,f,r,V,j,m,ok,sub,cv,live,rfl⟩ := h
  obtain ⟨back,k',new,tm⟩ := Bridge.trim_spec w pos (defaultRow z d) ch
    (m.fit.shrink sub) live l m.listed.valid m.slot
    (low g.L i) (high g.L i) g.H (low g.L i+q)
  have price := use.decrease m.positive s.1.2.1 g.L q b
  have dec := Nat.mul_le_mul_left (Ordered.length s.1.2.1 (low g.L i)
    (high g.L i) g.H (low g.L i+q)) max
  have calcZone : zone (s.1.1,i,q) =
      ((low g.L i,high g.L i,g.H,low g.L i+q),8) := by rw [e]; rfl
  simp only [Anchor.cut,Cost.bind,frame,calcZone,back]
  refine ⟨k' + charge s.1.2.1 g.C g.L g.H v b,?_,?_⟩
  · exact ⟨e,f,r,_,k',m,ok,Bridge.trimmed_le.trans sub,cv.insert i q, new,rfl⟩
  · rw [m.width] at tm
    unfold cutPrice
    omega

end GMP.Queries.Anchor
