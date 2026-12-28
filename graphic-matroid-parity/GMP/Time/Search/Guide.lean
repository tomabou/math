import GMP.Time.Search.Cross

/-!
# Simultaneous jumps by three table probes

The physical block representative need not be its logical name. The
third table records the predecessor of a logical name. Only these three
tables are borrowed while reading the paths to the root.
-/

namespace GMP.Search.Climb

open GMP.Cost GMP.Graphic UMP.HI Ordered.Input Names Track

abbrev Guide := Array ℕ × Array ℕ × Array ℕ

namespace Guide

abbrev rep (q : Guide) := q.1
abbrev label (q : Guide) := q.2.1
abbrev parent (q : Guide) := q.2.2

def block (q : Guide) (x : ℕ) := q.label[q.rep[x]?.getD 0]?.getD 0
def upNum (q : Guide) (x : ℕ) := q.parent[q.block x]?.getD 0

def look (z : Guide × ℕ) : Run (ℕ × ℕ) :=
  Cost.bind (Cost.read z.1.rep z.2 0) fun a =>
  Cost.bind (Cost.read z.1.label a 0) fun b =>
  Cost.bind (Cost.read z.1.parent b 0) fun p =>
  ret (b,p)

theorem look_checked : Expr Bit look := by certify_cost

theorem look_eq (q : Guide) (x : ℕ) : look (q,x) = ((q.block x,q.upNum x),6) := rfl

variable {n m : ℕ} {s : State (Node n m) Bit} {x y : Node n m} {f : Fork (Node n m)}
  {p r : Track} {q : Guide} {e i : ℕ}

structure Models (q : Guide) (s : State (Node n m) Bit) : Prop where
  name_eq : ∀ x, q.block (num x) = num (s.block x)
  parent_eq : ∀ x, q.upNum (num x) = num (up s x)

theorem Models.look_eq' (h : q.Models s) (a : Recorded s x p e i) :
    look (q,p.cur) = ((num (name s x i),num (walk s x (i+1))),6) := by
  rw [look_eq,a.next,h.name_eq,h.parent_eq,walk]
  rfl

end Guide

abbrev Jump := (ℕ × ℕ × ℕ) × Guide × Track × Track

namespace Jump

abbrev limit (z : Jump) := z.1.1
abbrev epoch (z : Jump) := z.1.2.1
abbrev joint (z : Jump) := z.1.2.2
abbrev guide (z : Jump) := z.2.1
abbrev left (z : Jump) := z.2.2.1
abbrev right (z : Jump) := z.2.2.2

def pair (w : ℕ × Jump) : Run Jump :=
  let z := w.2
  Cost.bind (Guide.look (z.guide,z.left.cur)) fun a =>
  Cost.bind (Guide.look (z.guide,z.right.cur)) fun b =>
  Cost.bind (Cost.frame visit ((z.1,w.1,b,z.guide,z.right),
    z.epoch,w.1,a.1,a.2,z.left)) fun u =>
  Cost.bind (Cost.frame visit ((u.1.1,u.1.2.2.2.1,u.2),
    u.1.1.2.1,u.1.2.1,u.1.2.2.1.1,u.1.2.2.1.2,u.1.2.2.2.2)) fun v =>
  ret (v.1.1,v.1.2.1,v.1.2.2,v.2)

theorem pair_checked : Checked Bit pair := by
  certify_cost [Guide.look_checked,visit_checked]

def tick (w : ℕ × Jump) : Run (Jump × Bool) :=
  Cost.bind (pair w) fun z =>
  Cost.bind (locate (z.epoch,z.left,z.right)) fun b =>
  Cost.bind (Cost.lt 0 b) fun t =>
  ret (((z.limit,z.epoch,b),z.2),t)

theorem tick_checked : Checked Bit tick := by
  certify_cost [pair_checked,locate_checked]

variable {n m N : ℕ} {s : State (Node n m) Bit} {x y : Node n m} {f : Fork (Node n m)}
  {p r : Track} {q : Guide} {e i j : ℕ}

theorem pair_eq (h : q.Models s) (a : Recorded s x p e i) (b : Recorded s y r e i)
    (N j : ℕ) :
    pair (i,(N,e,j),q,p,r) =
      (((N,e,j),q,nextTrack s x p e i,nextTrack s y r e i),34) := by
  simp only [pair,guide,left,right,epoch,h.look_eq' a,h.look_eq' b,Cost.bind,Cost.frame,
    visit_eq,nextTrack]
  rfl

theorem tick_val (h : q.Models s) (a : Recorded s x p e i) (b : Recorded s y r e i)
    (t : Meet s x y f) (le : i ≤ Meet.time s f) (N j : ℕ) :
    (tick (i,(N,e,j),q,p,r)).1 =
      (((N,e,if i = Meet.time s f then common s f else 0),
        q,nextTrack s x p e i,nextTrack s y r e i),decide (i = Meet.time s f)) := by
  simp only [tick,pair_eq h a b,Cost.bind_val,left,right,limit,epoch,t.test a b le,Cost.lt,ret]
  split
  · next eq => simp [eq,common,positive]
  · next ne => simp [ne]

theorem tick_cost (h : q.Models s) (a : Recorded s x p e i) (b : Recorded s y r e i)
    (N j : ℕ) : (tick (i,(N,e,j),q,p,r)).2 ≤ 46 := by
  simp only [tick,pair_eq h a b,Cost.bind_cost,left,right,epoch,Cost.lt,ret]
  have := (locate_spec e (nextTrack s x p e i) (nextTrack s y r e i)).2
  omega

end Jump
end GMP.Search.Climb
