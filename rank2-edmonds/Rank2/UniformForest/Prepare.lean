import Rank2.UniformForest.Receipt
import Rank2.UniformForest.Route

/-! Convert root-indexed stamp tags, edge answers, and the preceding
headers into the actual two directed slots at every vertex. -/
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

abbrev Notes (m p : ℕ) := Vector (Note m p) m
abbrev Bits (m : ℕ) := Vector Bool m

def Coded (S : Y.Stamps) (e : Notes m p) := ∀ i, Matches (S i) (e.get (atRoot Y i))

def Named (Y : Memory m p) (q : Y.nodes → Bool) (u : Bits m) :=
  ∀ i, u.get (atRoot Y i) = q i

def letter (e : Notes m p) (d : Sheet m) (v : Fin m) : Note m p :=
  match (d.read v).owner with
  | none => .empty
  | some r => e.get r

variable {e : Notes m p} {j : Bits m} {S : Y.Stamps} {c : Y.nodes → Bool}

theorem Coded.atOwner (hs : Coded S e) (hu : Describes d Y)
    (hv : Y.forest.active v = true) :
    Matches (S (Y.cover.owner v hv)) (letter e d v) := by
  rw [letter,hu.name _ _ (Y.cover.owner_mem _ hv)]
  exact hs _

namespace Scan

def cell (d : Sheet m) (e : Notes m p) (j : Bits m) (v : Fin m) : Forest.Bfs.Cell m :=
  let t := d.read v
  match t.owner with
  | none => quiet v
  | some r =>
    let s := e.get r
    let a := s.edge
    let b := a.getD (v,v)
    ⟨true,r,t.parent,s.locked,a.isSome,b.1,b.2,j.get r⟩

theorem cell_eq (hu : Describes d Y) (hs : Coded S e) (hj : Named Y c j)
    (he : Inside Y.forest.active D) (v : Fin m) :
    cell d e j v = sheet (S.legal he c) v := by
  cases hv : Y.forest.active v with
  | false =>
    have hn : (d.read v).owner = none := by
      cases ho : (d.read v).owner with
      | none => rfl
      | some t => rw [← hu.live v,ho] at hv;contradiction
    rw [sheet_off _ hv,cell,hn]
  | true =>
    obtain ⟨i,hi⟩ := Y.cover.cover v hv
    obtain ⟨hl,ho⟩ := (hs i).fields
    rw [sheet_on _ hi,cell,hu.name i v hi,hu.parent,Y.cover.parent_on i v hi]
    simp only [hj i,hl,ho]
    rfl

def prepare (d : Sheet m) (e : Notes m p) (j : Bits m) :
    Run (Vector (Forest.Bfs.Cell m) m) :=
  fill fun v => .step (cell d e j v) 96

theorem prepare_ok (hu : Describes d Y) (hs : Coded S e) (hj : Named Y c j)
    (he : Inside Y.forest.active D) :
    Post (prepare d e j) (fillW m 96) 0 (fun t => (fun v => t.get v) = sheet (S.legal he c)) := by
  apply (fill_ok (f:=fun v => Run.step (cell d e j v) 96) (w:=96) (b:=0)
    (P:=fun v t => t=sheet (S.legal he c) v)
    (fun v => ⟨cell_eq hu hs hj he v,le_rfl,le_rfl⟩)).imp
  exact fun _ ht => funext ht

end Scan
end Rank2.UniformForest
