import GMP.Queries.Leaf.Index

/-!
# Recovering a witness from the leaf index
-/

namespace GMP.Queries.Leaf

open GMP.Cost GMP.Structures.Mutations Stack Keys.Index
open Keys (Bit)

variable {X U Z Y : Type} {M h : ℕ} {z : Z} {t : Keys.Test U Y}
  {g : X → U} {rate : ℕ → ℕ} {P : X → Prop} {r : X → Bit}
  {x : Multiset (Row X)} {pool : Pool.Data X} {q : Y} {v : Maybe ℕ}

def ask (blank : X) (t : Keys.Test U Y) : Net.Machine (Cell X State) Z X Y :=
  fun s =>
  Cost.bind (frame (query t) ((s.1.1.1,s.1.2),s.1.1.2,s.2)) fun y =>
  Cost.bind (Pool.fetch blank (y.1.1,y.2.2.2)) fun w =>
  ret (((y.1.1,y.2.1),y.1.2),y.2.2.1,w.2)

theorem ask_checked (sc : Scalar Bit X) (w : Works t rate) (blank : X) :
    Checked Bit (ask (Z := Z) blank t) := by
  certify_cost [w.checkedQuery,Pool.fetch_checked sc blank]

def Exact (t : Keys.Test U Y) (h : ℕ) (P : X → Prop) (g : X → U) (q : Y) (r : X → Bit) :=
  ∀ a, P a → (t.Hit h (g a) q ↔ r a ≠ 0)

theorem witness (l : Legal M x) (p : Pool.Valid M pool x) (active : On P x)
    (e : Exact t h P g q r) (a : Answered t h (x.map (label g)) q v) (blank : X) :
    Bridge.Hit x r (v.1,(Pool.fetch blank (pool,v.2)).1.2) := by
  constructor
  · intro b
    obtain ⟨z,m,k⟩ := a.1 b
    obtain ⟨⟨i,u⟩,n,eq⟩ := Multiset.mem_map.mp m
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    have v : u ∈ x.map Prod.snd := Multiset.mem_map.mpr ⟨_,n,rfl⟩
    rw [(p.fetch (l.good _ n) blank).mpr n]
    exact ⟨v,(e u (active u v)).mp k⟩
  · rintro u ⟨m,nz⟩
    have h := (e u (active u m)).mpr nz
    obtain ⟨⟨i,f⟩,l,rfl⟩ := Multiset.mem_map.mp m
    exact a.2 ⟨i,_,Multiset.mem_map.mpr ⟨_,l,rfl⟩,h⟩

theorem query_spec (w : Works t rate) (e : Exact t h P g q r) (blank : X) (M : ℕ) (z : Z) :
    Responsive (ask blank t) M z P (Pool.Buffered M (free (seen M h t g))) q r
      (rate h+8) := by
  rintro ⟨pool,s⟩ x k ⟨a,b⟩ l active
  obtain ⟨back,hits,tm⟩ := w.answer b (legal l g) q
  dsimp only at back hits tm
  simp only [Bridge.Solves,ask,Cost.bind,frame,back,ret,Pool.fetch_cost]
  exact ⟨True.intro,witness l a active e hits blank,by omega⟩

end GMP.Queries.Leaf
