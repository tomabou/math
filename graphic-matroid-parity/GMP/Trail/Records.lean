import GMP.Trail.Depth
import GMP.Time.Search.Picture
import GMP.Time.Search.Four

/-!
# Indexing all nonzero two-unit codes by their first coordinate

The scan reads the three frozen arrays once, recording a
position, its successor, its level and its ancestry rank.
Position zero is skipped even on malformed input.
-/

namespace GMP.Trail

open GMP.Cost GMP.Graphic GMP.Near.Fixed

variable {C i j k a b N : ℕ} {f : ℕ → ℕ} {l u v : List ℕ}

open GMP.Search GMP.Panels.Ancestry

variable {p : Bank} {d : Atlas} {z : Index}

abbrev Source := Probe.Codes × Frozen.Grid × Charts
abbrev Library := Source × Index

def packet (z : Source × ℕ) : ℕ × Slot :=
  let code := Probe.code z.1.1 z.2
  let lev := (Shell.Position.readAt z.1.2.1 z.2).level
  let loc := (raw z.1.2.2 z.2).rank
  (if z.2 = 0 then 0 else code.1,z.2,code.2,lev,loc)

def packet_code : Formula Bit packet := by fixed_formula

abbrev Work := Source × Bank

def writeOne (z : ℕ × Work) : Run Work :=
  Cost.bind (packet_code.run (z.2.1,z.1)) fun a =>
  branch (Cost.eq a.1 0) (fun _ => ret z.2) (fun _ => Cost.edit z.2 a.1 a.2)

theorem write_checked : Checked Bit writeOne := by certify_cost [packet_code.check]

def fillOne (w : Work) (i : ℕ) :=
  let a := packet (w.1,i)
  if a.1 = 0 then w.2 else w.2.setIfInBounds a.1 a.2

theorem write_spec (w : Work) (i : ℕ) :
    writeOne (i,w) = ((w.1,fillOne w i),
      (packet_code.run (w.1,i)).2 + if (packet (w.1,i)).1 = 0 then 3 else 4) := by
  by_cases h : (packet (w.1,i)).1 = 0 <;>
    simp [writeOne,Cost.bind,packet_code.value,branch,Cost.eq,h,ret,Cost.edit,Cost.write,fillOne]

def recRows (z : ℕ × Work) : Run (ℕ × Work) :=
  Cost.loop z.1 (fun i s => Cost.frame writeOne (s.1,i,s.2)) z

theorem recRows_checked : Checked Bit recRows := by
  refine Checked.loop (body := fun x : ℕ × ℕ × Work => Cost.frame writeOne (x.2.1,x.1,x.2.2))
    (.fst .arg) ?_
  certify_cost [write_checked]

def blank (z : Source × ℕ) := Cost.extend z z.2 ((0,0,0,0) : Slot)

theorem blank_checked : Checked Bit blank := by certify_cost

def indexByFirst (a : Source) : Run Work :=
  Cost.bind (Cost.size a.1) fun n =>
  Cost.bind (blank (a,n)) fun x =>
  Cost.bind (recRows (x.1.2,x.1.1,x.2)) fun y =>
  ret y.2

theorem index_checked : Checked Bit indexByFirst := by
  certify_cost [blank_checked,recRows_checked]

def prepare (a : Source) : Run Library :=
  Cost.bind (indexByFirst a) (Cost.frame build)

theorem prepare_checked : Checked Bit prepare := by certify_cost [index_checked,build_checked]

end GMP.Trail
