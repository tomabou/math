import GMP.Time.Search.LogStore

/-!
# Borrowing and returning the directory and timestamps

Both kinds of mutation share exactly the same state transformation
after their plans have been prepared. The checked frame retains all
arrays disjoint from the returnable workspace.
-/

namespace GMP.Search.Change.Core

open GMP.Cost GMP.Graphic UMP.HI Names Ordered.Input Climb

abbrev Rest := ((Info × Array ℕ) × Journal) ×
  (Union.Bags × Arena.Store × Routes.Paths) × Flags × Probe.Witness

def rest (q : Core) : Rest :=
  ((q.1,q.log),(q.data.group.directory.2,q.data.slots.2,q.data.paths),q.data.flags,q.data.witness)

def sources (q : Core) : Sources := (q.guide,q.work,q.stamps)

def combine (z : Rest) (p : Sources) : Core :=
  (z.1.1,p.2.1,z.1.2,((p.1,z.2.1.1),(p.2.2,z.2.1.2.1),z.2.1.2.2),z.2.2)

variable {I : Type}

def write (f : I × Sources → Run Packet) (x : I × Core) : Run (Order × Core) :=
  Cost.bind (Cost.frame f (x.2.rest,x.1,x.2.sources)) fun u =>
  publish (u.2.1,combine u.1 u.2.2)

theorem write_checked {f : I × Sources → Run Packet} (h : Checked Bit f) :
    Checked Bit (write f) := by
  unfold write rest sources combine
  certify_cost [h,publish_checked]

def swapWork (q : Core) (v : Workspace) : Core := (q.1,v,q.log,q.data)

variable {n m k : ℕ} {x y : Node n m} {t w : State (Node n m) Bit}
  {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {fn g : Node n m → Physical.Code (Node n m)} {q : Core}
  {f : I × Sources → Run Packet} {arg : I}

theorem write_eq (send : Issued G.matrix s t k x y w q.guide q.stamps (f (arg,q.sources))) :
    let z := f (arg,q.sources)
    let p := publish (z.1.1,q.swapWork z.1.2.2.1)
    write f (arg,q) = (p.1,z.2+p.2+1) := by
  obtain ⟨a,b⟩ := send.tables
  simp only [write,Cost.bind,Cost.frame,combine,a,b]
  rfl

theorem Ready.swap (ok : q.Ready G s t fn) {v : Workspace} (h : v.Ready (Tree.capacity n m)) :
    (q.swapWork v).Ready G s t fn := ⟨ok.header,ok.list,h,ok.journal,ok.directory,ok.lineage⟩

end GMP.Search.Change.Core
