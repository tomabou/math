import Rank2.UniformForest.Install
import Rank2.UniformForest.Members

/-! A stamp occupies a constant number of words. A stored obstruction
on a whole subtree refers to its original persistent headers, compiled
owner index, and pivot vector. No copy of a subtree is charged to a
single vertex. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}

open Forest
variable {Y : Memory m p}

open Forest.Bfs
variable {J : Journal Y} {P : Draft J} {z : P.Report} {a : Fin m → Fin 2}
    {d : Sheet m} {r : P.Nodes} {v : Fin m}

open Circuit
variable {B D W : Support m}

structure Branch (m : ℕ) where
  rows : Sheet m
  roots : Slots.Book m m
  center : Fin m
  pin : Vector (Fin 2) m

structure Branch.Binds (b : Branch m) (t : Tree W) (a : Fin m → Fin 2) : Prop where
  root : b.center = t.root
  valid : b.roots.Valid
  area : ∀ v, b.roots.owners.get v = some b.center ↔ W v = true
  parent : ∀ v, W v = true → (b.rows.read v).parent = t.parent v
  pin : ∀ v, W v = true → b.pin.get v = a v

namespace Saved

def branch (u : Saved m p) (b : Slots.Book m m) (v : Fin m) (pin : Vector (Fin 2) m) :
    Branch m := ⟨u.data,b,v,pin⟩

theorem binds {u : Saved m p} {b : Slots.Book m m} (h : u.Grouped b) (i : u.model.nodes)
    {pin : Vector (Fin 2) m} (hp : ∀ v, u.model.forest.set i v = true → pin.get v = a v) :
    (u.branch b (atRoot u.model i) pin).Binds (u.model.forest.tree i) a where
  root := rfl
  valid := h.valid
  area := h.indices i
  parent v hv := (u.parent_eq v).trans (u.model.cover.parent_on i v hv)
  pin := hp

end Saved

inductive Receipt (m p : ℕ) where
  | two (i j : Line m) (c d : Fin p)
  | self (i : Fin m) (c d : Fin p)
  | locked (b : Branch m) (c : Fin p) (i j : Fin m) (mode : Tag)

def Protects (s : Seal B (Fin p)) (e : Receipt m p) : Prop :=
  match s with
  | .two i j c d _ _ => e = .two i j c d
  | .self i c d _ => e = .self i c d
  | .locked _ t c a i j u _ _ _ =>
    ∃ b, e = .locked b c i j u ∧ b.Binds t a

theorem Protects.enlarge {s : Seal B (Fin p)} {e : Receipt m p}
    (h : Protects s e) (hB : Inside B D) : Protects (s.enlarge hB) e := by
  cases s <;> exact h

def OrBlank (s : Option (Seal B (Fin p))) (e : Option (Receipt m p)) : Prop :=
  match s with
  | none => e = none
  | some g => ∃ t, e = some t ∧ Protects g t

theorem OrBlank.blank {s : Option (Seal B (Fin p))} {e : Option (Receipt m p)}
    (h : OrBlank s e) : e.isNone = s.isNone := by
  cases s with
  | none => rw [show e = none from h];rfl
  | some g => obtain ⟨t,rfl,_⟩ := h; rfl

inductive Note (m p : ℕ) where
  | empty
  | inner (t : Receipt m p)
  | outer (i j : Fin m) (c d : Fin p) (mode : Bool)

def Matches (s : Stamp D B (Fin p)) (e : Note m p) : Prop :=
  match s with
  | .free => e = .empty
  | .inner g => ∃ t, e = .inner t ∧ Protects g t
  | .outer i j c d b _ _ _ => e = .outer i j c d b

namespace Note

def locked : Note m p → Bool
  | .inner _ => true
  | _ => false

def edge : Note m p → Option (Fin m × Fin m)
  | .outer i j .. => some (i,j)
  | _ => none

def own (s : Option (Receipt m p)) := s.elim Note.empty Note.inner

end Note

theorem OrBlank.own {s : Option (Seal B (Fin p))} {e : Option (Receipt m p)}
    (h : OrBlank s e) :
    Matches (D:=D) (s.elim Stamp.free Stamp.inner) (Note.own e) := by
  cases s with
  | none => rw [show e = none from h];rfl
  | some g =>
    obtain ⟨t,rfl,ht⟩ := h
    exact ⟨t,rfl,ht⟩

theorem Matches.fields {s : Stamp D B (Fin p)} {e : Note m p} (h : Matches s e) :
    e.locked = s.locked ∧ e.edge = s.edge := by
  cases s with
  | free => rw [show e = .empty from h];exact ⟨rfl,rfl⟩
  | inner =>
    obtain ⟨t,rfl,_⟩ := h
    exact ⟨rfl,rfl⟩
  | outer i j c d b => rw [show e = .outer i j c d b from h];exact ⟨rfl,rfl⟩

end Rank2.UniformForest
