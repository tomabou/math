import GMP.Time.Search.DeskTarget

/-!
# A single table and a store of indexed small graphs
-/

namespace GMP.Search.Desk

open GMP.Cost GMP.Queries.Digit Mini Mini.Local Orbit

abbrev Slot := ℕ × ℕ × ℕ
abbrev Node (X : Type) := (X × Array Slot) × Array ℕ × Data
abbrev Shelf (X : Type) := Kit × Node X
abbrev Order (X : Type) := Shelf X × Bool × Args

structure Library (X : Type) where
  service : Collection Sample X Allowed
  display : X → Values3
  access : View Bit display
  valid : ∀ {k n z x}, service.ok k n z x → Records k n z (display x)

def localLibrary : Library Recorder :=
  ⟨recorder,fields,view_fields,fun h => raw h⟩

theorem slot_scalar : Scalar Bit Slot := by repeat' constructor

namespace Library

variable {X Y : Type} (p : Library X)

theorem cells (p : Library X) : Cost.Cell Bit (Node X) :=
  .pair (.pair p.service.cell (.ref (.scalar slot_scalar)))
    (.pair (.ref (.scalar .index)) (.scalar data_scalar))

def panel (q : Shelf X) : Panel := (q.1,q.2.2.1,p.display q.2.1.1)
def command (z : Order X) : Command := (p.panel z.1,z.1.2.2.2,z.2)

def see (x : X) := ret (p.display x)
theorem see_expr : Expr Bit p.see := .value (by repeat' constructor) p.access

def useJob (h : Job Y) (z : Order X) : Run (Shelf X × Y) :=
  Cost.bind (p.see z.1.2.1.1) fun d =>
  Cost.bind (Cost.frame h.run (z.1.2.1,(z.1.1,z.1.2.2.1,d),z.1.2.2.2,z.2)) fun w =>
  ret ((w.2.1.1,w.1,w.2.1.2.1,w.2.2.1),w.2.2.2)

def reset (s : Shelf X) (d : Data) : Shelf X := (s.1,s.2.1,s.2.2.1,d)

theorem useJob_checked (h : Job Y) : Checked Bit (p.useJob h) := by
  unfold useJob
  certify_cost [p.see_expr,h.checked]

theorem useJob_eq {h : Job Y} {z : Order X} {d : Data} {y : Y} {c : ℕ}
    (q : h.run (p.command z) = ((p.panel z.1,d,y),c)) :
    p.useJob h z = ((reset z.1 d,y),c+2) := by
  unfold command panel at q
  simp only [useJob,see,Cost.bind,Cost.frame,ret,q,reset]
  congr 1
  omega

structure Valid (k n : ℕ) (z : Entries Sample) (name : Names) (s : Shelf X) : Prop where
  table : Kit.Valid k s.1
  records : p.service.ok k n z s.2.1.1
  size : s.2.1.2.size = n
  count : s.2.2.1.size = n
  slot : ∀ i < n, s.2.1.2[i]? = some (name i,key (z i),level (z i))
  levels : ∀ i < n, s.2.2.1[i]? = some (level (z i))

variable {p} {s : Shelf X} {b : System} {name : Names} {n k : ℕ} {z : Entries Sample}

theorem Valid.ready (g : p.Valid b.k b.n b.z name s) : Ready b (p.panel s) :=
  ⟨g.table,p.valid g.records,g.levels⟩

theorem Valid.reset (g : p.Valid k n z name s) (d : Data) :
    p.Valid k n z name (Library.reset s d) :=
  ⟨g.table,g.records,g.size,g.count,g.slot,g.levels⟩

end Library

end GMP.Search.Desk

