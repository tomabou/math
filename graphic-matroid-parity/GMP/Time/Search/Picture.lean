import GMP.Time.Search.Palette

/-!
# Materialized position array and its field-by-field semantics
-/

namespace GMP.Search.Frozen

open GMP.Graphic GMP.Cost GMP.Panels.Ancestry Cuts Names Ordered.Input UMP.HI
open GMP.Structures.Generation

abbrev Grid := Array Shell.Position

def paint (a : Palette) : Run (Palette × Grid) :=
  fill Palette.draw Shell.Position.blank (a.book.dim,a)

theorem paint_checked : Checked Bit paint := by
  certify_cost [fill_checked Shell.Position.scalar Palette.draw_checked Shell.Position.blank]

theorem paint_eq (a : Palette) :
    (paint a).1.1 = a ∧ Reads (paint a).1.2 a.book.dim a.painted ∧
      (paint a).2 ≤ 3+69*a.book.dim := by
  have calls : Calls Palette.draw a a.book.dim a.painted 62 := fun i _ => a.draw_eq i
  obtain ⟨e,v,t⟩ := calls.spec Shell.Position.blank
  exact ⟨e,v,by unfold paint; omega⟩

variable {n m k i j a : ℕ} {x : Node n m} {t : UMP.HI.State (Node n m) Bit}
  {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m} {f : Family (Node n m)}
  {q : Book} {p : Tags.Table} {b : Memo} {d : Table} {r : Rows}
  {g : Climb.Guide} {u : Routes.Paths} {v : Table} {grid : Grid}

def atName (w : Grid) (x : Node n m) := Shell.Position.readAt w (num x)

structure Positioned (w : Grid) (G : Instance (Fin n) (Fin m)) (s : UMP.Selection m)
    (t : UMP.HI.State (Node n m) Bit) (k : ℕ) (f : Family (Node n m))
    (v : Table) (u : Routes.Paths) : Prop where
  size : w.size = Tree.capacity n m
  zero : Shell.Position.readAt w 0 = Shell.Position.blank
  level : ∀ x, (atName w x).level = ((config G.matrix s).frozen t k |>.level x).toNat
  shell : ∀ x, (atName w x).shell = owner v (num x) (f.cursor k (.raw x))
  side : ∀ x, (atName w x).side = (config G.matrix s).base x
  scanned : ∀ x, (atName w x).scanned = true ↔ t.Listed x
  source : ∀ x, (atName w x).source = true ↔ x ∈ (config G.matrix s).roots
  path : ∀ x : Node n m, (atName w x).path = Routes.Paths.ref u.2 (through v (num x))

def palette (n m : ℕ) (r : Rows) (g : Climb.Guide) (u : Routes.Paths)
    (k : ℕ) (p : Tags.Table) (q : Book) (b : Memo) (d v : Table) : Palette :=
  (((n,m),r,g,u),((k,p,q),b,d),v)

theorem Frame.positions (h : Frame f (config G.matrix s) t k p q)
    (hs : UMP.Independent G.matrix s) (ok : valid G.matrix s t) (chart : Tree.Chart G s r)
    (guide : g.Models t) (memo : Written b f k 0) (u : Routes.Paths) (d v : Table) :
    let a := palette n m r g u k p q b d v
    let z := paint a
    z.1.1 = a ∧ Positioned z.1.2 G s t k f v u ∧ z.2 ≤ 3+69*Tree.capacity n m := by
  let a := palette n m r g u k p q b d v
  let w := (paint a).1.2
  have eq : a.book.dim = Tree.capacity n m := h.book.stores.dimension
  obtain ⟨e,⟨sz,all⟩,tm⟩ := paint_eq a
  rw [eq] at sz all tm
  have get (i) (hi : i < Tree.capacity n m) :
      Shell.Position.readAt w i = a.painted i := by
    unfold Shell.Position.readAt w
    rw [all i hi]
    rfl
  have lookup (x : Node n m) : atName w x =
      (measure (num x) k m p g,owner v (num x) (f.cursor k (.raw x)),part n m r (num x),
        (Tags.get p (num x)).live,rootFlag n m r (num x),
        Routes.Paths.ref u.2 (through v (num x))) := by
    rw [atName,get _ (bound _),Palette.painted,ite_eq_right (positive x).ne']
    have e := memo.at_parent (u := .raw x) h True.intro (fun _ _ => Nat.zero_le _)
    rw [← e]
    rfl
  refine ⟨e,⟨sz,?_,?_,?_,?_,?_,?_,?_⟩,tm⟩
  · rw [get _ (N_pos _ _),Palette.painted,ite_eq_left rfl]
  · intro x; rw [lookup]; exact measure_eq ok h.tags guide x
  · intro x; rw [lookup]
  · intro x; rw [lookup]; exact part_eq chart x
  · intro x; rw [lookup,h.tags.reads]; exact Tags.data_live ok
  · intro x; rw [lookup]; exact rootFlag_iff chart hs x
  · intro x; rw [lookup]

end GMP.Search.Frozen
