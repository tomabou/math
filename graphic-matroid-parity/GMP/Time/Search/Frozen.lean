import GMP.Time.Search.Freeze
import GMP.Tree.Sorted

/-!
# Semantic contract of the frozen schedule

All arrays are projections of one scalar run. Creation numbers and
semantic HI states are specification parameters only. A snapshot
allows the raw table, compressed cut forest, scanned order, gate
book, and two-unit contact representation to be used independently.
-/

namespace GMP.Search.Frozen

open GMP.Graphic GMP.Cost GMP.Panels.Ancestry Cuts Names Ordered.Input UMP.HI

variable {n m : ℕ}

structure Snapshot (G : Instance (Fin n) (Fin m)) (s : UMP.Selection m)
    (t : State (Node n m) Bit) (k : ℕ) (a : Archive) where
  hs : UMP.Independent G.matrix s
  ok : valid G.matrix s t
  round : a.round = k
  dimensions : a.palette.1.1 = (n,m)
  chart : Tree.Chart G s a.rows
  sorted : ∃ high, Tree.Sorted n a.rows high
  guide : a.guide.Models t
  slots : Timeline.Stores a.timeline t.vl
  scans : a.scans = Scans.output t.vl
  family : Family (Node n m)
  frame : Frame family (config G.matrix s) t k a.tags a.book
  written : Written a.jump family k 0
  recorded : Recorded a.cuts family (config G.matrix s) t k
  positions : Positioned a.positions G s t k family a.cuts a.paths
  code : Node n m → GMP.Search.Physical.Code (Node n m)
  physical : GMP.Search.Physical.Chart (config G.matrix s) (Change.baseAt G s) t code
  stores : Probe.Stores a.codes code
  value : ℕ → UMP.Selection m
  image : Routes.Image a.paths t value

variable {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {k j i : ℕ} {x y : Node n m} {t : State (Node n m) Bit} {a : Archive}

namespace Snapshot

def fits (h : Snapshot G s t k a) : Fits (Tree.capacity n m,a.cuts) :=
  h.recorded.fits h.frame

theorem scan_iff (h : Snapshot G s t k a) (x : Node n m) :
    num x ∈ a.scans.toList ↔ (atName a.positions x).scanned = true := by
  rw [h.scans,Scans.output_iff h.ok,h.positions.scanned]

theorem scan_nodup (h : Snapshot G s t k a) : a.scans.toList.Nodup := by
  rw [h.scans]
  exact Scans.output_once h.ok

theorem visible (h : Snapshot G s t k a) (x : Node n m) (y : Node n m)
    (sep : t.block x ≠ t.block y) :
    (Probe.lookup (a.witness,num x,num y)).1 = GMP.Search.Physical.bit t.A x y :=
  Probe.lookup_correct h.chart h.hs h.stores h.physical sep

theorem gate_ok (h : Snapshot G s t k a) : Shell.Tape.Valid a.gates h.value :=
  (Routes.Paths.Data.book h.image).valid

theorem shell_iff (h : Snapshot G s t k a) (x : Node n m)
    (hi : h.family.keep k i) (o : h.family.outer k i) :
    (atName a.positions x).shell = num (h.family.row i).bud ↔ Includes h.family i x := by
  rw [h.positions.shell]
  exact h.recorded.owner_iff h.frame x i hi o

theorem shell (h : Snapshot G s t k a) (x : Node n m)
    (nz : (atName a.positions x).shell ≠ 0) :
    ∃ i, h.family.keep k i ∧ h.family.outer k i ∧ Includes h.family i x ∧
      (atName a.positions x).shell = num (h.family.row i).bud := by
  rw [h.positions.shell] at nz
  obtain ⟨i,kp,o,m⟩ := h.recorded.find h.frame x nz
  exact ⟨i,kp,o,m,(h.shell_iff x kp o).mpr m⟩

theorem names (h : Snapshot G s t k a) (i : ℕ) (hi : i < a.positions.size) :
    (Shell.Position.readAt a.positions i).shell < a.positions.size := by
  rw [h.positions.size] at hi ⊢
  by_cases z : i=0
  · subst i; rw [h.positions.zero]; exact hi
  let x := Names.decode n m i
  have e : num x = i := num_decode (Nat.pos_of_ne_zero z) hi
  rw [← e]
  by_cases eq : (atName a.positions x).shell = 0
  · rw [atName] at eq; rw [eq]; exact N_pos _ _
  obtain ⟨_,_,_,_,id⟩ := h.shell x eq
  rw [atName] at id
  rw [id]
  exact bound _

theorem exit (h : Snapshot G s t k a) (hi : h.family.keep k i)
    (mbr : x ∈ (h.family.row i).members) :
    (atName a.positions x).path < m+1+a.gates.size ∧
      h.value (atName a.positions x).path = Routes.project (t.path x) := by
  rw [h.positions.path,through,ite_eq_left (h.recorded.exit h.frame hi mbr)]
  exact h.image.read (h.frame.date.covered _ (h.frame.date.member hi.1) _ mbr)

theorem entrance (h : Snapshot G s t k a) (hi : h.family.keep k i)
    (o : h.family.outer k i) :
    let r := atName a.positions (h.family.row i).bud
    r.path < m+1+a.gates.size ∧
      h.value r.path = Routes.project (t.path (h.family.row i).tip) := by
  dsimp only
  rw [h.positions.path,h.recorded.entrance hi o]
  exact h.image.read (h.frame.date.labeled hi.1)

end Snapshot

variable {f : Family (Node n m)} {q : Book} {p : Tags.Table} {r : Rows}
  {g : Climb.Guide} {u : Routes.Paths} {l : Timeline.Table} {y : Probe.Codes}
  {fn : Node n m → GMP.Search.Physical.Code (Node n m)} {V : ℕ → UMP.Selection m}

theorem freezeRun_spec (h : Frame f (config G.matrix s) t k p q)
    (hs : UMP.Independent G.matrix s) (ok : valid G.matrix s t)
    (chart : Tree.Chart G s r) (sorted : ∃ high, Tree.Sorted n r high)
    (guide : g.Models t) (slots : Timeline.Stores l t.vl)
    (repr : GMP.Search.Physical.Chart (config G.matrix s) (Change.baseAt G s) t fn)
    (stores : Probe.Stores y fn) (image : Routes.Image u t V) :
    let z := freezeRun (y,l,((n,m),r,g,u),k,p,q)
    Nonempty (Snapshot G s t k z.1) ∧ z.2 ≤ 25+161*Tree.capacity n m := by
  obtain ⟨codes,lists,scans,one,two,w,v,pos,bill⟩ := h.freezeRun hs ok chart guide slots u y
  let a := (freezeRun (y,l,((n,m),r,g,u),k,p,q)).1
  have row : a.rows = r := congrArg (fun x => x.2.1) one
  have g' : a.guide = g := congrArg (fun x => x.2.2.1) one
  have path : a.paths = u := congrArg (fun x => x.2.2.2) one
  have tag : a.tags = p := congrArg (fun x => x.2.1) two
  have book : a.book = q := congrArg (fun x => x.2.2) two
  refine ⟨⟨show Snapshot G s t k a from
    ⟨hs,ok,congrArg Prod.fst two,congrArg Prod.fst one,?_,?_,?_,?_,scans,f,?_,w,v,?_,
      fn,repr,?_,V,?_⟩⟩,bill⟩
  · rw [row]; exact chart
  · rw [row]; exact sorted
  · rw [g']; exact guide
  · exact lists.symm ▸ slots
  · rw [tag,book]; exact h
  · rw [path]; exact pos
  · exact codes.symm ▸ stores
  · rw [path]; exact image

end GMP.Search.Frozen
